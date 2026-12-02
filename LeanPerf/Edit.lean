import Lean

/-!
# Edits and what a lint sees

Every lint proposes `Edit`s: a byte range of the module and the text that replaces it. A lint that
works on one command at a time gets that command as `Elaborated`: its syntax, the states before
and after it, its info trees and what it cost to elaborate.
-/

open Lean Elab

namespace LeanPerf

/-- Whether `LEANPERF_DEBUG`, a comma-separated list such as `golf,fold,pair`, names `topic`: the
    lints of that topic then say on standard error what they try and why they give up. -/
def debugging (topic : String) : IO Bool := do
  return ((← IO.getEnv "LEANPERF_DEBUG").getD "").splitOn "," |>.contains topic

/-- The milliseconds each lint has taken in this process, for `LEANPERF_DEBUG=time`. -/
initialize lintTimes : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

/-- Run `act`, adding the milliseconds it takes to `name`'s total in `lintTimes`. -/
def timed (name : String) (act : IO α) : IO α := do
  let t0 ← IO.monoMsNow
  try act finally
    let dt := (← IO.monoMsNow) - t0
    lintTimes.modify fun m => m.insert name (m.getD name 0 + dt)

/-- Whether a build elaborates the command's proof in a task of its own: a single `theorem`, or
    Mathlib's `lemma`, which expands to one, also after `open … in` or `set_option … in`. -/
partial def provedAsync (cmd : Syntax) : Bool :=
  cmd.isOfKind `lemma ||
    (cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.theorem) ||
    (cmd.isOfKind ``Parser.Command.in && provedAsync cmd[2])

/-- The state after a command as a build of the module leaves it. LeanPerf elaborates commands in
    line, where the instances that a theorem's proof finds stay cached for the later commands; a
    build elaborates the proof in a task of its own and later commands search again. Measure as the
    build does: after a theorem, keep the persistent instance cache from before it. The cache of the
    statement's own searches goes too, which overcounts the rare repeated one. -/
def asBuilt (cmd : Syntax) (before after : Command.State) : Command.State :=
  if provedAsync cmd then { after with env := after.env.setSynthCache before.env.synthCache }
  else after

/-- The threads a build proves theorems on. Lean's pool has one per core; a fixed number keeps
    LeanPerf's choices the same on every machine. -/
def buildWorkers : Nat := 8

/-- How long a build of a module takes, from what each command costs and whether its proof runs in
    a task of its own (`provedAsync`). The build elaborates commands in order, and hands each
    theorem's proof, when it reaches it, to the first of `workers` threads that is free; the module
    is done when its last command and every proof are. Moving one theorem's proof into another can
    then lengthen the build without adding work. On the ten costliest Riemann modules, the ratio of
    this span before and after `--golf` follows the build's wall time (within 0.11).

    The span, the heartbeats of the commands that run in order, and the command whose proof ends
    the build, when one does rather than the commands in order. -/
def buildProfile (costs : Array (Bool × Nat)) (workers := buildWorkers) : Nat × Nat × Option Nat := Id.run do
  let mut clock := 0
  let mut free : Array Nat := Array.replicate (max workers 1) 0
  let mut done := 0
  let mut last := none
  for (async, h) in costs, k in [:costs.size] do
    if async then
      let mut i := 0
      for j in [1:free.size] do
        if free[j]! < free[i]! then i := j
      let stop := max clock free[i]! + h
      free := free.set! i stop
      if stop > done then
        done := stop
        last := some k
    else clock := clock + h
  return if done > clock then (done, clock, last) else (clock, clock, none)

/-- The span of `buildProfile`. -/
def buildSpan (costs : Array (Bool × Nat)) (workers := buildWorkers) : Nat :=
  (buildProfile costs workers).1

/-- `costs` once the proofs of commands `moved` are part of command `into`'s, and the commands in
    `moved` are gone. -/
def moveCost (costs : Array (Bool × Nat)) (moved : List Nat) (into : Nat) : Array (Bool × Nat) :=
  let extra := moved.foldl (fun n k => n + (costs[k]?.map (·.2)).getD 0) 0
  (moved.foldl (fun c k => c.set! k (true, 0)) costs).modify into fun (a, h) => (a, h + extra)

/-- `costs` once commands `a` to `b` are rewritten into text that costs `used`: the commands among
    them that are not theorems keep their cost, and the rest is the proof of command `b`. -/
def rewriteCost (costs : Array (Bool × Nat)) (a b used : Nat) : Array (Bool × Nat) := Id.run do
  let mut c := costs
  let mut sync := 0
  for k in [a:b] do
    match c[k]? with
    | some (false, h) => sync := sync + h
    | _ => c := c.set! k (true, 0)
  return c.modify b fun (x, _) => (x, used - sync)

/-- A replacement of source text that a lint proposes. -/
structure Edit where
  rule : String
  message : String
  range : Syntax.Range
  newText : String
  /-- The steps the edit takes out of its command, or 1000 for each declaration it removes
      (`Steps.worth`). -/
  gain : Nat := 0
  /-- The raw heartbeats the edit saves where its lint measured them, by replaying the steps it
      replaces and the steps that replace them; 0 where it did not. -/
  saved : Int := 0
  deriving Inhabited

/-- The most valuable set of pairwise disjoint intervals among `order`, which lists them by where they
    end: interval `i` is `[start i, stop i)` and is worth `worth i`. Weighted interval scheduling. An
    interval is taken only when it adds value, so of two equal choices the one listed first wins.
    Returns the chosen intervals in the order of `order`. -/
def bestDisjoint (order : Array Nat) (start stop : Nat → Nat) (worth : Nat → Int) : Array Nat := Id.run do
  let order := order.filter (worth · > 0)
  let mut best : Array Int := #[0]
  let mut prev : Array Nat := #[]
  for h : k in [:order.size] do
    let i := order[k]
    -- The intervals listed before `i` that end by its start.
    let mut lo := 0
    let mut hi := k
    while lo < hi do
      let mid := (lo + hi) / 2
      if stop order[mid]! ≤ start i then lo := mid + 1 else hi := mid
    prev := prev.push lo
    best := best.push (max best[k]! (best[lo]! + worth i))
  let mut out := #[]
  let mut k := order.size
  while k > 0 do
    if best[k]! > best[k-1]! then
      out := out.push order[k-1]!
      k := prev[k-1]!
    else k := k - 1
  return out.reverse

/-- One command of the module, elaborated without errors. -/
structure Elaborated where
  input : String
  map : FileMap
  fileName : String
  cmd : Syntax
  pctx : Parser.ParserModuleContext
  ctx : Command.Context
  before : Command.State
  after : Command.State
  /-- The command's info trees, read in the environment before it, so that a replayed `simp`
      cannot use the lemma the command declares. -/
  trees : Array InfoTree
  /-- Raw heartbeats the command took to elaborate. -/
  spent : Nat

end LeanPerf
