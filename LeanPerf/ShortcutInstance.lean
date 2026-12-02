import LeanPerf.Edit
import LeanPerf.Propose

/-! # Shortcut instances

Expensive instance searches can recur in successive commands. We use Lean's structured trace to
find the problems, then check the cost and theorem statements of the suffix with shortcuts in it.
-/

open Lean Elab Meta

namespace LeanPerf.ShortcutInstance

/-- Read the expression carried by a lazy trace message without delaborating it to text. -/
private partial def expressions (msg : MessageData) (ctx : PPContext) : BaseIO (Array Expr) := do
  match msg with
  | .withContext c m =>
    expressions m { ctx with env := c.env, lctx := c.lctx, mctx := c.mctx, opts := c.opts }
  | .withNamingContext n m =>
    expressions m { ctx with currNamespace := n.currNamespace, openDecls := n.openDecls }
  | .tagged _ m | .nest _ m | .group m => expressions m ctx
  | .compose a b => return (← expressions a ctx) ++ (← expressions b ctx)
  | .ofLazy f _ =>
    -- MessageData.ofExpr sends its Expr to this hook when the lazy message is forced.
    let capture (c : PPContext) (e : Expr) : IO FormatWithInfos :=
      pure ⟨.nil, (∅ : PrettyPrinter.InfoPerPos).insert 0 (.ofTermInfo {
        elaborator := .anonymous, stx := .missing, lctx := c.lctx,
        expectedType? := none, expr := (instantiateMVarsCore c.mctx e).1 })⟩
    let env := ppExt.modifyState ctx.env ({ · with ppExprWithInfos := capture })
    let ctx := { ctx with env, opts := ctx.opts.setBool `pp.raw false }
    if let some (.ofFormatWithInfos data) := (← f (some ctx)).get? MessageData then
      if let some (.ofTermInfo ti) := data.infos.get? 0 then
        return #[ti.expr]
    return #[]
  | _ => return #[]

/-- One successful search, with the context in which its problem and answer were recorded. -/
private structure Search where
  type : Expr
  value : Expr
  ctx : PPContext
  /-- Raw heartbeats. -/
  cost : Float

/-- Read the untimed result trace attached to a synthesis search. -/
private partial def answer (msg : MessageData) (ctx : PPContext) : BaseIO (Option Expr) := do
  match msg with
  | .withContext c m => answer m { ctx with env := c.env, lctx := c.lctx, mctx := c.mctx, opts := c.opts }
  | .withNamingContext n m =>
    answer m { ctx with currNamespace := n.currNamespace, openDecls := n.openDecls }
  | .trace d body _ =>
    if d.cls == `Meta.synthInstance && d.result?.isNone then
      return ← result body ctx
    return none
  | _ => return none
where
  result (msg : MessageData) (ctx : PPContext) : BaseIO (Option Expr) := do
    match msg with
    | .withContext c m => result m { ctx with env := c.env, lctx := c.lctx, mctx := c.mctx, opts := c.opts }
    | .withNamingContext _ m => result m ctx
    | .compose (.ofFormatWithInfos label) body =>
      if (label.fmt.pretty 80).startsWith "result " then
        if let #[value] ← expressions body ctx then return some value
      return none
    | _ => return none

/-- The searches profiled, in raw heartbeats: about 5 ms of elaboration. A build searches again in
    every theorem's proof, so a search this short pays for a shortcut when enough theorems repeat
    it. Heartbeats, unlike milliseconds, do not depend on what else the machine is doing. -/
def searchFloor : Nat := 150000

/-- Find timed successful searches and their direct result messages. -/
private partial def searches (msg : MessageData) (ctx : PPContext) (acc : Array Search) :
    BaseIO (Array Search) := do
  match msg with
  | .withContext c m =>
    searches m { ctx with env := c.env, lctx := c.lctx, mctx := c.mctx, opts := c.opts } acc
  | .withNamingContext n m =>
    searches m { ctx with currNamespace := n.currNamespace, openDecls := n.openDecls } acc
  | .tagged _ m | .nest _ m | .group m => searches m ctx acc
  | .compose a b => searches b ctx (← searches a ctx acc)
  | .trace data msg children =>
    let cost := data.stopTime - data.startTime
    let mut acc := acc
    if data.cls == `Meta.synthInstance && cost ≥ searchFloor.toFloat && (data.result? matches some .success) then
      if let #[type] ← expressions msg ctx then
        for child in children.reverse do
          if let some value ← answer child ctx then
            acc := acc.push { type, value, ctx, cost }
            break
    children.foldlM (fun acc m => searches m ctx acc) acc
  | _ => return acc

/-- Close the problem over the locals used by its type and the instances used by its answer. Return
    the closed type and the answer as a function of the same binders. -/
private def close (search : Search) : MetaM (Option (Expr × Expr)) := do
  let value ← instantiateMVars search.value
  let value ← if value.hasFVar then zetaReduce value else pure value
  let mut target ← instantiateMVars search.type
  if target.hasMVar then
    unless ← isDefEq target (← inferType value) do return none
    target ← instantiateMVars target
  if target.hasFVar then target ← zetaReduce target
  if target.hasMVar || value.hasMVar || target.hasSorry || value.hasSorry then return none
  let mut needed := collectFVars {} target
  let mut lctx ← getLCtx
  let usedByValue := (collectFVars {} value).fvarIds
  for id in usedByValue do
    if let some d := lctx.find? id then
      if d.binderInfo.isInstImplicit then
        needed := collectFVars needed d.toExpr
  let mut binders := #[]
  for d? in lctx.decls.toArray.reverse do
    let some d := d? | continue
    unless needed.fvarSet.contains d.fvarId do continue
    if d.isLet then return none
    let type ← zetaReduce (← instantiateMVars d.type)
    needed := collectFVars needed type
    let bi := if d.binderInfo.isInstImplicit then BinderInfo.instImplicit else BinderInfo.implicit
    lctx := (lctx.setType d.fvarId type).setBinderInfo d.fvarId bi
    binders := binders.push d.toExpr
  -- A proof-only ordinary hypothesis cannot be synthesized by an instance.
  unless usedByValue.all needed.fvarSet.contains do return none
  let mut used : NameSet := {}
  for (x, i) in binders.reverse.zipIdx do
    let name := (lctx.get! x.fvarId!).userName.eraseMacroScopes
    let name := if name.isStr && !name.hasMacroScopes && !name.isInternalDetail && !used.contains name then
      name else Name.mkSimple s!"x{i}"
    if used.contains name then return none
    used := used.insert name
    lctx := lctx.setUserName x.fvarId! name
  let (type, value) ← withLCtx lctx #[] do
    return (← mkForallFVars binders.reverse target, ← mkLambdaFVars binders.reverse value)
  if type.hasMVar || type.hasFVar || value.hasMVar || value.hasFVar then return none
  return some (Propose.withoutMetadata type, Propose.withoutMetadata value)

/-- Rename universe parameters in order of occurrence. -/
private def normLevels (e : Expr) : Expr :=
  let params := (collectLevelParams {} e).params
  e.instantiateLevelParams params.toList ((List.range params.size).map fun i => mkLevelParam (.num `u i))

/-- Use bound indices and ignore names when grouping searches. -/
private def key (type : Expr) : MetaM ExprStructEq := do
  let e ← Core.transform type (post := fun e => return .done (match e with
    | .forallE _ d b bi => .forallE .anonymous d b bi
    | .lam _ d b bi => .lam .anonymous d b bi
    | .letE _ t v b nondep => .letE .anonymous t v b nondep
    | e => e))
  return ⟨normLevels e⟩

private structure Group where
  type : Expr
  /-- The answer of the first search, a function of the binders of `type`. -/
  value : Expr
  first : Nat
  sites : Array (Nat × Float)
  total : Float
  peak : Float

/-- The expensive instance problems observed so far. -/
abbrev Groups := Std.HashMap ExprStructEq Group

/-- Profile a command from its original state so tracing does not count toward its baseline or
    affect the state used by subsequent commands. -/
def scan (groups : Groups) (index : Nat) (cmd : Syntax) (ctx : Command.Context)
    (before : Command.State) : IO Groups := do
  let opts := before.scopes.head!.opts
  let opts := trace.profiler.threshold.set (opts.setBool `trace.profiler true) searchFloor
    |>.setBool `trace.profiler.useHeartbeats true |>.setBool `trace.profiler.serve false
    |>.erase `trace.profiler.output |>.setBool `trace.Meta.synthInstance true
  let opts := [`apply, `instances, `tryResolve, `answer, `resume].foldl
    (fun opts n => opts.setBool (`trace.Meta.synthInstance ++ n) false) opts
  let before := { before with
    scopes := before.scopes.modifyHead ({ · with opts })
    infoState := { enabled := false } }
  let .ok ((), after) ← ((Command.elabCommandTopLevel cmd).run ctx |>.run before).toIO'
    | return groups
  if after.messages.hasErrors then return groups
  let mut groups := groups
  for msg in after.messages.toList do
    for search in ← searches msg.data { env := before.env } #[] do
      let c := search.ctx
      let action : MetaM (Option (Expr × Expr × ExprStructEq)) := do
        let some (type, value) ← close search | return none
        return some (type, value, ← key type)
      let result ← try
          pure (← (action.run' { lctx := c.lctx } { mctx := c.mctx }).toIO
            { fileName := ctx.fileName, fileMap := ctx.fileMap, maxHeartbeats := 0
              options := c.opts.setBool `trace.profiler false |>.setBool `trace.Meta.synthInstance false }
            { env := c.env }).1
        catch _ => pure none
      let some (type, value, k) := result | continue
      groups := groups.alter k fun
        | some g => some { g with
            sites := match g.sites.back? with
              | some (i, c) => if i == index then g.sites.set! (g.sites.size - 1) (i, c + search.cost)
                  else g.sites.push (index, search.cost)
              | none => #[(index, search.cost)]
            total := g.total + search.cost
            peak := max g.peak search.cost }
        | none => some { type, value, first := index, sites := #[(index, search.cost)], total := search.cost
                         peak := search.cost }
  return groups

private structure Shortcut where
  name : Name
  type : Expr
  text : String
  problem : String

private inductive Printing where
  | compact | typed | analyzed | explicit

/-- Print the closed type as an instance signature in the insertion scope, without its body: the
    signature, the problem, and the search's answer. -/
private def render (g : Group) (first : Propose.Record) (printing : Printing) :
    IO (Option (String × String × String)) := do
  let scope := first.before.scopes.head!
  let action : MetaM (String × String × String) := forallTelescope g.type fun xs body => do
    let mut binders := ""
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty := (← ppExpr d.type).pretty 100000
      if d.binderInfo.isInstImplicit then
        binders := binders ++ s!" [{d.userName} : {ty}]"
      else
        binders := binders ++ " {" ++ s!"{d.userName} : {ty}" ++ "}"
    let problem := (← ppExpr body).pretty 100000
    -- Every argument of the answer, so that elaborating it searches for no instance.
    let answer ← withOptions (fun o => o.setBool `pp.explicit true |>.setBool `pp.proofs true
        |>.setBool `pp.fieldNotation false |>.setBool `pp.fullNames true |>.setBool `pp.analyze false) do
      return (← ppExpr (g.value.beta xs)).pretty 100000
    return (s!"{binders} : {problem}", problem, answer)
  let opts := scope.opts.setBool `pp.universes false |>.setBool `pp.raw false
  let opts := match printing with
    | .compact => opts
    | .typed => opts.setBool `pp.funBinderTypes true |>.setBool `pp.coercions.types true
    -- Lean's analysis adds the annotations that a term needs to elaborate back to itself.
    | .analyzed => opts.setBool `pp.analyze true |>.setBool `pp.proofs true
    -- Every argument, proofs and universes included, without field notation: `⋯` and an implicit
    -- argument that the statement does not determine both fail to elaborate.
    | .explicit => opts.setBool `pp.fullNames true |>.setBool `pp.explicit true |>.setBool `pp.proofs true
        |>.setBool `pp.universes true |>.setBool `pp.fieldNotation false
  try
    return some (← action.run'.toIO
      { fileName := first.ctx.fileName, fileMap := first.ctx.fileMap, options := opts,
        currNamespace := scope.currNamespace, openDecls := scope.openDecls, maxHeartbeats := 0 }
      { env := first.before.env }).1
  catch _ => return none

/-- Whether a shortcut's elaborated type or answer is the search's, up to universe names, or else
    definitionally equal to it: a printed numeral, for instance, elaborates through `OfNat`. -/
private def same (env : Environment) (a b : Expr) (budget : Nat) : IO Bool := do
  let (a, b) := (normLevels a, normLevels b)
  if a.equal b then return true
  try
    let (r, _) ← ((Meta.isDefEq a b).run' {} {}).toIO
      { fileName := "<shortcut>", fileMap := default, maxHeartbeats := 1000 * budget } { env }
    return r
  catch _ => return false

/-- The longest answer that a shortcut spells out. -/
def answerLimit : Nat := 2000

/-- Elaborate the shortcut before accepting its printed type. The shortcut spells out the search's
    answer, so that a build does not search even once, or else searches with `inferInstance`. -/
private def prepare (g : Group) (first : Propose.Record) (before : Command.State)
    (debug : Bool) (name := "") : IO (Option (Shortcut × Command.State)) := do
  unless g.type.getUsedConstants.all before.env.contains do
    if debug then IO.eprintln s!"shortcut at command {g.first}: type refers to unavailable declarations"
    return none
  -- Messages name the problem as Lean usually prints it, whichever printing elaborates.
  let display := (← render g first .compact).map (·.2.1)
  -- A shortcut that takes longer to elaborate than the searches it replaces saves nothing. A
  -- printing that does not elaborate can otherwise run to the module's own limit: on a Riemann
  -- module, minutes for searches of 100 ms. The budget is in thousands of raw heartbeats.
  let budget := max 2000 (2 * g.total.toUInt64.toNat / 1000)
  for printing in [Printing.compact, .typed, .analyzed, .explicit] do
    let some (sig, problem, answer) ← render g first printing
      | if debug then IO.eprintln s!"shortcut at command {g.first}: unable to print its type"
        continue
    let answers := if answer.length ≤ answerLimit && (answer.splitOn "⋯").length == 1 then [answer] else []
    -- Uses find the same instance either way: keep the body that is cheaper to elaborate.
    let mut best : Option (Shortcut × Command.State × Nat) := none
    for body in answers ++ ["inferInstance"] do
      for modifier in if before.scopes.head!.isNoncomputable then [""] else ["", "noncomputable "] do
        let text := modifier ++ "instance" ++ name ++ sig ++ " := " ++ body ++ "\n\n"
        let h0 ← IO.getNumHeartbeats
        match ← Propose.elabAll s!"set_option maxHeartbeats {budget} in\n{text}" first.ctx before with
        | .error errs =>
          if debug then
            IO.eprintln s!"shortcut {(problem.take 200).toString}: {(errs[0]?.getD "").take 400}"
        | .ok after =>
          let cost := (← IO.getNumHeartbeats) - h0
          let mut found := false
          for (name, info) in after.env.constants.map₂.toList do
            if before.env.contains name || !isInstanceCore after.env name then continue
            let type := Propose.withoutMetadata info.type
            let some value := info.value? true | continue
            if !(← same after.env type g.type budget) || value.hasSorry then
              if debug then IO.eprintln s!"shortcut {(problem.take 200).toString}: printed type changed or contains sorry"
              continue
            if body != "inferInstance" && !(← same after.env (Propose.withoutMetadata value) g.value budget) then
              if debug then IO.eprintln s!"shortcut {(problem.take 200).toString}: printed answer changed"
              continue
            found := true
            if best.all (cost < ·.2.2) then
              best := some ({ name, type, text, problem := display.getD problem }, after, cost)
          if found then break
          if debug then IO.eprintln s!"shortcut {(problem.take 200).toString}: no instance with the expected type"
    if let some (shortcut, after, _) := best then return some (shortcut, after)
  return none

/-- Whether the commands are in the same still-open namespace and section. -/
private def sameScope (records : Array Propose.Record) (a b : Nat) : Bool := Id.run do
  let (some first, some last) := (records[a]?, records[b]?) | return false
  let scope := first.before.scopes
  let other := last.before.scopes
  return scope.length == other.length && scope.head!.currNamespace == other.head!.currNamespace &&
    (records.extract (min a b) (max a b + 1)).all (fun r => r.before.scopes.length ≥ scope.length)

/-- Try a group at its earliest site. Return one insertion only after checking the entire suffix. -/
private def attempt (input : String) (records : Array Propose.Record) (groups : Array Group)
    (baselines : IO.Ref (Std.HashMap Nat (Nat × Array (Bool × Nat)))) (minSaving : Nat) (debug : Bool) :
    IO (Option Edit) := do
  let some a := groups.map (·.first) |>.min? | return none
  let some first := records[a]? | return none
  let some last := records.back? | return none
  let some range := first.cmd.getRange? (canonicalOnly := true)
    | if debug then IO.eprintln s!"shortcut: no source range for command {a}"
      return none
  let pos := range.start
  unless groups.all (sameScope records a ·.first) do return none
  let mut before := first.before
  let mut shortcuts := #[]
  for g in groups do
    let some (shortcut, after) ← prepare g first before debug | return none
    if last.after.env.contains shortcut.name then
      -- Reserving an anonymous name here could rename a later instance in the original suffix.
      let ns := first.before.scopes.head!.currNamespace
      let mut i := 1
      let fresh (i : Nat) := Name.mkSimple s!"leanperfShortcut{i}"
      while [before.env, last.after.env].any (fun env =>
          let n := ns ++ fresh i
          env.contains n || env.contains (mkPrivateName env n)) do
        i := i + 1
      let some (shortcut, after) ← prepare g first before debug s!" {fresh i}" | return none
      before := after
      shortcuts := shortcuts.push shortcut
    else
      before := after
      shortcuts := shortcuts.push shortcut
  let keep := last.after.env.constants.map₂.toList.toArray.filterMap fun (n, info) =>
    if !first.before.env.contains n && !Replay.generated n && (info matches .thmInfo _) then some n else none
  let insertion := String.join (shortcuts.toList.map (·.text))
  let suffix := String.Pos.Raw.extract input pos input.rawEndPos
  -- The verifier elides info trees. Measure the original the same way when another lint needed them.
  let (base, baseline) ← if first.before.infoState.enabled then do
    if let some base := (← baselines.get)[a]? then pure base
    else
      let start ← IO.getNumHeartbeats
      let timeline ← IO.mkRef #[]
      let .ok _ ← Propose.elabAll suffix first.ctx first.before timeline | return none
      let base := ((← IO.getNumHeartbeats) - start, ← timeline.get)
      baselines.modify (·.insert a base)
      pure base
    else
      let rest := records.extract a records.size
      pure (rest.foldl (· + ·.heartbeats) 0, rest.map fun r => (provedAsync r.cmd, r.heartbeats))
  let required := max ((← Steps.tolerance base) + 1) minSaving
  if base ≤ required then return none
  let timeline ← IO.mkRef #[]
  match ← Propose.verifyCost (insertion ++ suffix) first.ctx first.before last.after keep
      (budget := some (base - required)) (added := shortcuts.map fun s => (s.name, s.type)) (timeline := timeline) with
  | .error errs =>
    if debug then IO.eprintln s!"shortcut group rejected: {errs.toList.take 2}"
    return none
  | .ok cost =>
    -- A shortcut is elaborated before the theorems after it start, and saves time only in those
    -- that search: it must not lengthen a build beyond noise either.
    let earlier := (records.extract 0 a).map fun r => (provedAsync r.cmd, r.heartbeats)
    let (was, now) := (buildSpan (earlier ++ baseline), buildSpan (earlier ++ (← timeline.get)))
    if now > was + (← Steps.tolerance was) then
      if debug then IO.eprintln s!"shortcut group rejected: a build would take {now / 1000} heartbeats, not {was / 1000}"
      return none
    let saved := base - cost
    let names := ", ".intercalate (shortcuts.toList.map fun s => s!"`{s.problem}`")
    return some { rule := "shortcutInstance", range := ⟨pos, pos⟩, newText := insertion, saved
                  message := s!"Add shortcut instances for {names}, saving {saved / 1000} heartbeats" }

/-- The raw heartbeats of elaborating command `r` from state `s`, unless it fails or declares a
    theorem whose statement differs from the original's. -/
private def elabCost (r : Propose.Record) (s : Command.State) : IO (Option Nat) := do
  let h0 ← IO.getNumHeartbeats
  match ← ((Command.elabCommandTopLevel r.cmd).run r.ctx |>.run s).toIO' with
  | .ok ((), s') =>
    let used := (← IO.getNumHeartbeats) - h0
    if s'.messages.hasErrors then return none
    for (n, info) in s'.env.constants.map₂.toList do
      if s.env.contains n || !(info matches .thmInfo _) then continue
      let some old := r.after.env.find? n | continue
      unless (Propose.withoutMetadata old.type).equal (Propose.withoutMetadata info.type) do return none
    return some used
  | .error _ => return none

/-- What a shortcut for `g` saves beside the shortcuts `accepted` of its scope: each command where
    its searches ran, elaborated from the state before it with `accepted`, with and without the new
    one, less what the new one costs to elaborate. A first estimate, which spares a whole-suffix check
    for each candidate; `sites` keeps each command's state with `accepted` and its cost there. The
    shortcut is named `leanperfShortcutProbe{probe}`, apart from the others. -/
private def marginal (records : Array Propose.Record) (g : Group) (accepted : Array Shortcut) (probe : Nat)
    (sites : IO.Ref (Std.HashMap Nat (Command.State × Nat))) (debug : Bool) : IO (Option (Shortcut × Int)) := do
  let some first := records[g.first]? | return none
  let plain (s : Command.State) := { s with messages := {}, infoState := { enabled := false } }
  -- The state before a command with the accepted shortcuts, and the command's cost there.
  let withAccepted (k : Nat) (r : Propose.Record) : IO (Option (Command.State × Nat)) := do
    if let some x := (← sites.get)[k]? then return some x
    let mut st := plain r.before
    for a in accepted do
      let .ok st' ← Propose.elabAll a.text r.ctx st | return none
      st := plain st'
    let some c ← elabCost r st | return none
    sites.modify (·.insert k (st, c))
    return some (st, c)
  let some (base0, _) ← withAccepted g.first first | return none
  let some (shortcut, _) ← prepare g first base0 debug s!" leanperfShortcutProbe{probe}" | return none
  let h0 ← IO.getNumHeartbeats
  let .ok _ ← Propose.elabAll shortcut.text first.ctx base0 | return none
  let mut saved : Int := -(((← IO.getNumHeartbeats) - h0 : Nat) : Int)
  for (k, _) in g.sites do
    let some r := records[k]? | return none
    let some (st, base) ← withAccepted k r | return none
    let .ok with_ ← Propose.elabAll shortcut.text r.ctx st
      | if debug then IO.eprintln s!"shortcut at command {g.first}: does not elaborate at command {k}"
        return none
    let some c ← elabCost r (plain with_)
      | if debug then IO.eprintln s!"shortcut at command {g.first}: command {k} fails or changes a statement with it"
        return none
    saved := saved + base - c
  return some (shortcut, saved)

/-- Try the qualifying shortcuts together. Also estimate each alone where its searches ran, and
    check those that save more than a tie together, one group per scope; if one of those groups
    fails, accumulate individually profitable shortcuts in order of their searches' cost instead,
    each addition improving on the previous verified suffix. Keep whichever saves most. -/
def edit (input : String) (records : Array Propose.Record) (groups : Groups) (minSaving : Nat)
    (targeted : Syntax → Bool) : IO (Option Edit) := do
  let debug ← debugging "shortcut"
  let candidates := groups.valuesArray.filter fun g =>
    -- A spelled-out answer saves even a single search.
    g.total ≥ (10 * searchFloor).toFloat &&
      g.sites.any (fun (i, _) => records[i]?.any (targeted ·.cmd))
  let candidates := candidates.qsort fun a b => a.total > b.total || (a.total == b.total && a.first < b.first)
  if debug then
    IO.eprintln s!"shortcut: {groups.size} measured problems, {candidates.size} candidates"
    for g in groups.valuesArray do
      IO.eprintln s!"shortcut problem at command {g.first}: {g.sites.size} sites, {g.total.toUInt64 / 1000} heartbeats in all, {g.peak.toUInt64 / 1000} at most"
  if candidates.isEmpty then return none
  let baselines ← IO.mkRef {}
  let together ← attempt input records candidates baselines minSaving debug
  if candidates.size == 1 then return together
  -- All of them together can carry shortcuts that cost more than they save, or that make one
  -- another's searches moot, so build up groups too: in order of their searches' cost, each
  -- candidate joins its scope's group when it saves more than a tie where it searched, beside
  -- those already in. Each group is then checked as a whole.
  let mut scopes : Array (Array Group × Array Shortcut × IO.Ref (Std.HashMap Nat (Command.State × Nat))) := #[]
  for g in candidates, probe in [:candidates.size] do
    let i ← match scopes.findIdx? fun (gs, _, _) => gs[0]?.any (sameScope records g.first ·.first) with
      | some i => pure i
      | none => do scopes := scopes.push (#[], #[], ← IO.mkRef {}); pure (scopes.size - 1)
    let some (gs, shortcuts, sites) := scopes[i]? | continue
    let some (shortcut, m) ← marginal records g shortcuts probe sites debug | continue
    if debug then IO.eprintln s!"shortcut at command {g.first}: saves {m / 1000} heartbeats where it searched"
    if m < Steps.heartbeatFloor then continue
    -- The sites' states now hold one more shortcut.
    sites.set {}
    scopes := scopes.set! i (gs.push g, shortcuts.push shortcut, sites)
  let mut picked : Array Edit := together.toArray
  let mut failed : Array Group := #[]
  for (gs, _, _) in scopes do
    if gs.isEmpty then continue
    match ← attempt input records gs baselines minSaving debug with
    | some r => picked := picked.push r
    | none => failed := failed ++ gs
  if failed.isEmpty then return (picked.qsort (·.saved > ·.saved))[0]?
  -- A shortcut can change a statement where it did not search: verify one addition at a time.
  let candidates := failed
  let mut accepted : Array (Array Group × Edit) := #[]
  for candidate in candidates do
    if let some i := accepted.findIdx? fun (gs, _) => gs[0]?.any (sameScope records candidate.first ·.first) then
      let (chosen, best) := accepted[i]!
      let group := chosen.push candidate
      if let some result ← attempt input records group baselines minSaving debug then
        if best.saved < result.saved then accepted := accepted.set! i (group, result)
    else if let some result ← attempt input records #[candidate] baselines minSaving debug then
      accepted := accepted.push (#[candidate], result)
  return (accepted.map (·.2) ++ picked |>.qsort (·.saved > ·.saved))[0]?

end LeanPerf.ShortcutInstance
