import LeanPerf.Edit
import LeanPerf.Prune
import LeanPerf.Steps

/-!
# Redundant tactic steps from the info tree

A step can leave its goals unchanged, or repeat a local hypothesis. The command is
elaborated with the proposed deletions before the edits can be applied.
-/

open Lean Elab

namespace LeanPerf.Cut

/-- This module implements these two lints. -/
def rules : List String := ["noOpStep", "duplicateHave"]

private abbrev RangeKey := Nat × Nat

private def key (r : Syntax.Range) : RangeKey := (r.start.byteIdx, r.stop.byteIdx)

private def haveName? : Syntax → Option Name
  | `(tactic| have $id:ident : $_:term := $_:term) => some id.getId
  | `(tactic| have $id:ident := $_:term) => some id.getId
  | _ => none

/-- Collect the written steps from blocks that have more than one step. -/
private partial def candidates (stx : Syntax) (acc : Array Syntax) : Array Syntax := Id.run do
  let mut acc := acc
  if stx.isOfKind ``Parser.Tactic.tacticSeq1Indented then
    let args := stx[0].getArgs
    if args.size ≥ 3 then
      for i in [:(args.size + 1) / 2] do
        let step := args[2 * i]!
        unless Steps.structural.contains step.getKind || step.isOfKind ``Parser.Tactic.classical ||
            step.isOfKind ``Parser.Tactic.«case'» do
          acc := acc.push step
  return stx.getArgs.foldl (fun acc child => candidates child acc) acc

private def instantiated (mctx : MetavarContext) (expr : Expr) : Expr :=
  if expr.hasMVar then (instantiateMVarsCore mctx expr).1 else expr

/-- Check whether the recorded tactic leaves all its goals and their local declarations intact. -/
private def unchanged (ti : TacticInfo) : Bool :=
  let before := ti.mctxBefore
  let after := ti.mctxAfter
  let sameExpr (a b : Expr) :=
    a.equal b && (instantiated before a).equal (instantiated after b)
  ti.goalsBefore == ti.goalsAfter && ti.goalsBefore.all fun goal => Id.run do
    if (after.getExprAssignmentCore? goal).isSome ||
        (after.getDelayedMVarAssignmentCore? goal).isSome then return false
    let some a := before.findDecl? goal | return false
    let some b := after.findDecl? goal | return false
    return sameExpr a.type b.type && a.localInstances.size == b.localInstances.size &&
      (a.localInstances.zip b.localInstances).all (fun (x, y) =>
        x.className == y.className && sameExpr x.fvar y.fvar) &&
      a.lctx.decls.size == b.lctx.decls.size &&
      (a.lctx.decls.toArray.zip b.lctx.decls.toArray).all fun
        | (none, none) => true
        | (some x, some y) =>
          x.fvarId == y.fvarId && x.userName == y.userName && x.kind == y.kind &&
          x.binderInfo == y.binderInfo && x.isLet == y.isLet && sameExpr x.type y.type &&
          (match x.value? (allowNondep := true), y.value? (allowNondep := true) with
            | none, none => true
            | some v, some w => sameExpr v w
            | _, _ => false)
        | _ => false

private structure Sites where
  runs : Std.HashMap RangeKey (Array TacticInfo) := {}
  uses : Std.HashMap FVarId (Array (Syntax.Range × LocalContext)) := {}
  binders : Std.HashMap Name (Array Syntax.Range) := {}

private def record (kinds : Std.HashMap RangeKey SyntaxNodeKind) (readTerms : Bool)
    (info : Info) (sites : Sites) : Sites := Id.run do
  let some r := info.stx.getRange? (canonicalOnly := true) | return sites
  match info with
  | .ofTacticInfo ti =>
    unless kinds[key r]? == some ti.stx.getKind do return sites
    return { sites with runs := sites.runs.alter (key r) fun xs => some ((xs.getD #[]).push ti) }
  | .ofTermInfo ti =>
    unless readTerms && ti.stx.isIdent do return sites
    let .fvar id := ti.expr | return sites
    if ti.isBinder then
      return { sites with binders := sites.binders.alter ti.stx.getId fun rs => some ((rs.getD #[]).push r) }
    return { sites with uses := sites.uses.alter id fun rs => some ((rs.getD #[]).push (r, ti.lctx)) }
  | _ => return sites

/-- The deletion and all renamed references form a single edit. -/
private def duplicate? (input : String) (tokens : Parser.TokenTable) (sites : Sites)
    (lines : Syntax.Range) (name : Name)
    (ti : TacticInfo) : Option Edit := do
  let g :: rest := ti.goalsBefore | none
  let g' :: rest' := ti.goalsAfter | none
  guard (rest == rest')
  let before ← ti.mctxBefore.findDecl? g
  let after ← ti.mctxAfter.findDecl? g'
  let new ← after.lctx.findFromUserName? name
  guard (before.lctx.find? new.fvarId |>.isNone)
  let uses := (sites.uses[new.fvarId]?.getD #[]).filter (fun (r, _) => lines.stop ≤ r.start)
  let uses := uses.qsort (·.1.start < ·.1.start)
  let last := uses.foldl (fun p (r, _) => max p r.stop) lines.stop
  let type := instantiated ti.mctxAfter new.type
  let mut replacement := none
  for old in before.lctx do
    let n := old.userName
    unless !n.isAnonymous && !n.isInaccessibleUserName && !n.hasMacroScopes &&
        !old.isImplementationDetail &&
        (before.lctx.findFromUserName? n).any (·.fvarId == old.fvarId) do continue
    unless type.equal (instantiated ti.mctxAfter old.type) do continue
    if (sites.binders[n]?.getD #[]).any (fun r => lines.stop ≤ r.start && r.start < last) then continue
    unless uses.all (fun (_, lctx) => (lctx.findFromUserName? n).any fun d =>
        d.fvarId == old.fvarId || (d.fvarId == new.fvarId && (lctx.find? old.fvarId).isSome)) do continue
    replacement := some n
    break
  let n ← replacement
  let spelling := n.toStringWithToken (escape := true) (fun token => (tokens.find? token).isSome)
  let mut newText := ""
  let mut cursor := lines.stop
  let mut prev := none
  for (r, _) in uses do
    if prev == some r then continue
    guard (cursor ≤ r.start && Steps.uncommented (String.Pos.Raw.extract input r.start r.stop))
    newText := newText ++ String.Pos.Raw.extract input cursor r.start ++ spelling
    cursor := r.stop
    prev := some r
  return { rule := "duplicateHave", range := ⟨lines.start, last⟩, newText,
           message := s!"Use the existing hypothesis `{n}` in place of `{name}`" }

/-- Propose deletions using the recorded runs of each written tactic step. -/
def edits (e : Elaborated) (rules : List String) : IO (Array Edit) := do
  let noOp := rules.contains "noOpStep"
  let duplicate := rules.contains "duplicateHave"
  let steps := (candidates e.cmd #[]).filterMap fun stx => do
    let name := if duplicate then haveName? stx else none
    guard (noOp || name.isSome)
    let r ← stx.getRange? (canonicalOnly := true)
    let lines ← Prune.wholeLines? e.input e.map r
    return (key r, stx.getKind, lines, name)
  if steps.isEmpty then return #[]
  let kinds := steps.foldl (fun acc (k, kind, _, _) => acc.insert k kind)
    ({} : Std.HashMap RangeKey SyntaxNodeKind)
  let sites := e.trees.foldl (fun acc tree => tree.foldInfo (fun _ => record kinds duplicate) acc)
    ({} : Sites)
  let mut out := #[]
  for (k, _, lines, name) in steps do
    let some runs := sites.runs[k]? | continue
    if noOp && runs.all unchanged then
      out := out.push { rule := "noOpStep", range := lines, newText := "",
                        message := "This step leaves its goals unchanged" }
    if let some n := name then
      let proposal := duplicate? e.input (Parser.getTokenTable e.pctx.env) sites lines n
      let some edit := proposal runs[0]! | continue
      -- One source occurrence can run on several goals under a tactic combinator.
      if (runs.extract 1 runs.size).all (fun ti =>
          (proposal ti).any fun other => other.range == edit.range && other.newText == edit.newText) then
        out := out.push edit
  return out

end LeanPerf.Cut
