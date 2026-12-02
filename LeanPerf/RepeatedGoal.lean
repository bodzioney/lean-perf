import LeanPerf.Edit
import LeanPerf.Replay

/-!
# Repeated proofs of the same goal

The module groups closed statements with the same hypotheses and estimates the heartbeats
saved by proving each statement once.
-/

open Lean Elab Meta

namespace LeanPerf.RepeatedGoal

private abbrev BlockKey := String.Pos.Raw × String.Pos.Raw × SyntaxNodeKind

private def key (r : Syntax.Range) (stx : Syntax) : BlockKey :=
  (r.start, r.stop, stx.getKind)

/-- Index the tactic info to look for by the range and kind of the written block. A bullet's
    own info includes the other goals, so use the sequence it runs after focusing. -/
private partial def blocks (stx : Syntax) (acc : Std.HashMap BlockKey (Syntax.Range × Syntax)) :
    Std.HashMap BlockKey (Syntax.Range × Syntax) := Id.run do
  let mut acc := acc
  if stx.isOfKind ``Parser.Term.byTactic || stx.isOfKind ``Lean.cdot then
    let seq := stx[1]
    let recorded := if stx.isOfKind ``Lean.cdot then seq else stx
    if let (some r, some rr) := (stx.getRange? (canonicalOnly := true), recorded.getRange? (canonicalOnly := true)) then
      acc := acc.insert (key rr recorded) (r, seq)
  return stx.getArgs.foldl (fun acc child => blocks child acc) acc

/-- Recognize a single inexpensive closer, including an `exact` of a local hypothesis. -/
private def cheap (seq : Syntax) (lctx : LocalContext) : Bool := Id.run do
  let body := seq[0]
  let args := if body.isOfKind ``Parser.Tactic.tacticSeqBracketed then body[1] else body[0]
  if args.getNumArgs != 1 then return false
  match args[0] with
  | `(tactic| rfl) | `(tactic| trivial) | `(tactic| assumption) => return true
  | `(tactic| exact $h:ident) => return (lctx.findFromUserName? h.getId).isSome
  | _ => return false

private structure Site where
  range : Syntax.Range
  seq : Syntax
  ci : ContextInfo
  mctx : MetavarContext
  goal : MVarId
  spent : Nat

/-- Close the goal type over the locals its type and proof use, including dependencies of the
    binders. Walk the context backwards to find dependencies before abstracting in its order. -/
private def statement (g : MVarId) (ti : TacticInfo) (decl : MetavarDecl) :
    MetaM (Option (Expr × ExprStructEq)) := do
  setMCtx ti.mctxAfter
  let proof ← zetaReduce (← instantiateMVars (mkMVar g))
  if proof.hasExprMVar then return none
  let target ← zetaReduce (← instantiateMVars decl.type)
  let mut used := collectFVars (collectFVars {} target) proof
  let mut lctx := decl.lctx
  let mut binders := #[]
  for d? in decl.lctx.decls.toArray.reverse do
    let some d := d? | continue
    unless used.fvarSet.contains d.fvarId do continue
    let type ← zetaReduce (← instantiateMVars d.type)
    used := collectFVars used type
    lctx := lctx.setType d.fvarId type
    binders := binders.push d.toExpr
  let stmt ← withLCtx lctx decl.localInstances do
    instantiateMVars (← mkForallFVars binders.reverse target.consumeMData)
  if stmt.hasMVar || stmt.hasFVar || stmt.getUsedConstants.any Replay.generated then return none
  let normalized ← Core.transform stmt (post := fun e => return .done (match e with
    | .forallE _ d b bi => .forallE .anonymous d b bi
    | .lam _ d b bi => .lam .anonymous d b bi
    | .letE _ t v b nondep => .letE .anonymous t v b nondep
    | e => e))
  return some (stmt, ⟨normalized⟩)

private structure Group where
  statement : Expr
  sites : Array Site

/-- The groups of statements found in the commands read so far. -/
abbrev Groups := Std.HashMap ExprStructEq Group

/-- Record the outermost qualifying blocks without replaying single occurrences. -/
def scan (e : Elaborated) (groups : Groups) : IO Groups := do
  let written := blocks e.cmd {}
  if written.isEmpty then return groups
  let runs := e.trees.foldl (fun acc tree => tree.foldInfo (init := acc) fun ci info acc => Id.run do
    let .ofTacticInfo ti := info | return acc
    let [g] := ti.goalsBefore | return acc
    unless ti.goalsAfter.isEmpty do return acc
    let some r := ti.stx.getRange? (canonicalOnly := true) | return acc
    let some (range, seq) := written[key r ti.stx]? | return acc
    return acc.push (({ range, seq, ci, mctx := ti.mctxBefore, goal := g, spent := e.spent } : Site), ti))
    (#[] : Array (Site × TacticInfo))
  let runs := runs.qsort fun (a, _) (b, _) =>
    a.range.start < b.range.start || (a.range.start == b.range.start && b.range.stop < a.range.stop)
  let mut groups := groups
  let mut outer : Option Syntax.Range := none
  -- With `LEANPERF_GOALS_LOG`, every qualifying block is written down, nested ones too: joined across
  -- modules, the log shows what the project proves more than once.
  let log ← IO.getEnv "LEANPERF_GOALS_LOG"
  for (site, ti) in runs do
    let nested := outer.any (fun r => r.start ≤ site.range.start && site.range.stop ≤ r.stop)
    if nested && log.isNone then continue
    let some decl := site.mctx.findDecl? site.goal | continue
    if cheap site.seq decl.lctx then continue
    let some (stmt, k) ← Replay.inFile e.map site.ci decl.lctx do
      tryCatchRuntimeEx (statement site.goal ti decl) (fun _ => pure none)
      | continue
    if let some path := log then
      let pp ← Replay.inFile e.map site.ci {} do
        tryCatchRuntimeEx (do return (← ppExpr stmt).pretty 200) (fun _ => pure (toString stmt))
      let pp := " ".intercalate ((pp.splitOn "\n").map (·.trimAscii.toString))
      let h ← IO.FS.Handle.mk path .append
      h.putStrLn (Json.mkObj [("key", toString (hash k)), ("statement", (pp.take 300).toString),
        ("file", e.fileName), ("line", (e.map.toPosition site.range.start).line),
        ("bytes", site.range.stop.byteIdx - site.range.start.byteIdx), ("nested", nested),
        ("spent", e.spent)]).compress
    if nested then continue
    outer := some site.range
    groups := groups.alter k fun
      | some group => some { group with sites := group.sites.push site }
      | none => some { statement := stmt, sites := #[site] }
  return groups

/-- A message at the first site of a repeated statement. -/
structure Report where
  range : Syntax.Range
  message : String

/-- Print raw heartbeats in the same units as `--count`, retaining the fractional part. -/
private def heartbeats (raw : Nat) : String :=
  let frac := toString (1000 + raw % 1000)
  s!"{raw / 1000}.{frac.drop 1}"

/-- Measure every site of each repeated statement and report the savings in source order. -/
def reports (map : FileMap) (groups : Groups) : IO (Array Report) := do
  let repeated := groups.toArray.filterMap fun (_, group) => do
    guard (group.sites.size > 1)
    return (← group.sites[0]?, group)
  let repeated := repeated.qsort (·.1.range.start < ·.1.range.start)
  let mut out := #[]
  for (first, group) in repeated do
    let mut costs := #[]
    for s in group.sites do
      let some run ← Replay.run s.ci map s.mctx s.goal s.seq (Replay.capFor s.ci s.spent) | break
      unless run.goals.isEmpty do break
      costs := costs.push run.heartbeats
    unless costs.size == group.sites.size do continue
    let pp ← Replay.inFile map first.ci {} do
      tryCatchRuntimeEx (do return (← ppExpr group.statement).pretty 160)
        (fun _ => pure (toString group.statement))
    let pp := " ".intercalate ((pp.splitOn "\n").map (·.trimAscii.toString))
    let pp := if pp.length > 160 then (pp.take 159).toString ++ "…" else pp
    let total := costs.foldl (· + ·) 0
    let saved := total - costs.foldl min costs[0]!
    let lines := ", ".intercalate (group.sites.toList.map fun s => toString (map.toPosition s.range.start).line)
    let msg := s!"{costs.size} sites prove {pp}, ~{heartbeats (total / costs.size)} heartbeats each, " ++
      s!"~{heartbeats saved} heartbeats to save (lines {lines})"
    out := out.push { range := first.range, message := msg }
  return out

end LeanPerf.RepeatedGoal
