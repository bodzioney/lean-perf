import Lean

/-! How much a project proves more than once, read from its kernel terms without elaborating
anything. Every `have h : T := p` of a proof survives in its term as a non-dependent `let` whose type
is the proposition `T`. Each such `T` is closed over the binders that `T` and `p` mention, and the
binders their types mention, and closed statements are compared up to binder names. Build it with
`lake build sharing` and run it from the project's root:

    lake env PATH/TO/lean-perf/.lake/build/bin/sharing ROOT [PREFIX…]

`ROOT` is a module that imports the project; the theorems counted are those of the modules whose
names start with one of the `PREFIX`es, by default the first component of `ROOT`. -/

open Lean

/-- The number of nodes of `e`, counting shared subterms once, up to `limit`. -/
partial def dagSize (e : Expr) (limit : Nat) : Nat := Id.run do
  let mut seen : Std.HashSet UInt64 := {}
  let mut todo := #[e]
  let mut n := 0
  while let some x := todo.back? do
    todo := todo.pop
    if seen.contains x.hash then continue
    seen := seen.insert x.hash
    n := n + 1
    if n ≥ limit then return n
    match x with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return n

/-- A `have` of a proof: its closed statement and the size of its proof. -/
structure Found where
  stmt : Expr
  size : Nat

/-- The `have`s of a proof term. The binders in scope are kept as free variables, `stack`, innermost
    last, and `budget` bounds the nodes visited. -/
partial def haves (e : Expr) (stack : Array (FVarId × Name × Expr)) (budget : IO.Ref Nat)
    (out : IO.Ref (Array Found)) (next : IO.Ref Nat) : IO Unit := do
  if (← budget.get) == 0 then return
  budget.modify (· - 1)
  let fresh : IO FVarId := do
    let k ← next.modifyGet fun k => (k, k + 1)
    return ⟨Name.mkNum `_share k⟩
  match e with
  | .app f a => haves f stack budget out next; haves a stack budget out next
  | .lam n t b _ | .forallE n t b _ =>
    haves t stack budget out next
    let id ← fresh
    haves (b.instantiate1 (.fvar id)) (stack.push (id, n, t)) budget out next
  | .letE n t v b nondep =>
    haves t stack budget out next
    haves v stack budget out next
    if nondep then
      -- A statement closed over less than its proof uses would claim what the proof did not show.
      let mut used : Std.HashSet FVarId := {}
      let mut pending := (collectFVars (collectFVars {} t) v).fvarIds
      while let some x := pending.back? do
        pending := pending.pop
        if used.contains x then continue
        used := used.insert x
        if let some (_, _, ty) := stack.find? (·.1 == x) then
          pending := pending ++ (collectFVars {} ty).fvarIds
      let mut stmt := t
      for (id, nm, ty) in stack.reverse do
        if used.contains id then stmt := .forallE nm ty (stmt.abstract #[.fvar id]) .default
      unless stmt.hasFVar do
        out.modify (·.push { stmt, size := dagSize v 1000000 })
    let id ← fresh
    haves (b.instantiate1 (.fvar id)) (stack.push (id, n, t)) budget out next
  | .mdata _ b | .proj _ _ b => haves b stack budget out next
  | _ => pure ()

def main (args : List String) : IO UInt32 := do
  let root :: prefixes := args.map String.toName
    | IO.eprintln "usage: sharing ROOT [PREFIX…]"; return 1
  let prefixes := if prefixes.isEmpty then [root.getRoot] else prefixes
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024)
  let inProject (m : Name) : Bool := prefixes.any (·.isPrefixOf m)
  -- A `have` of data, such as `have n : ℤ := …`, states no fact.
  let isProp (e : Expr) : IO Bool := do
    try
      let (b, _) ← ((Meta.isProp e).run' {} {}).toIO
        { fileName := "<sharing>", fileMap := default, maxHeartbeats := 0 } { env }
      return b
    catch _ => return false
  let modName (c : Name) : Option Name :=
    (env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?
  -- Where each closed statement occurs (declaration, module) and the size of its proof there.
  let mut table : Std.HashMap Expr (Array (Name × Name × Nat)) := {}
  let mut theorems := 0
  let mut count := 0
  let next ← IO.mkRef 0
  for (c, info) in env.constants.toList do
    let some m := modName c | continue
    unless inProject m do continue
    let .thmInfo t := info | continue
    if c.isInternalDetail then continue
    theorems := theorems + 1
    let out ← IO.mkRef #[]
    haves t.value #[] (← IO.mkRef 2000000) out next
    for f in ← out.get do
      unless ← isProp f.stmt do continue
      count := count + 1
      table := table.alter f.stmt fun xs => some ((xs.getD #[]).push (c, m, f.size))
  let repeated := table.toArray.filter fun (_, xs) => xs.size > 1
  let spread (xs : Array (Name × Name × Nat)) (key : Name × Name × Nat → Name) : Nat :=
    (xs.map key).toList.eraseDups.length
  let crossDecl := repeated.filter fun (_, xs) => spread xs (·.1) > 1
  let crossMod := repeated.filter fun (_, xs) => spread xs (·.2.1) > 1
  -- Proving each statement once keeps its smallest proof.
  let saving (xs : Array (Name × Name × Nat)) : Nat :=
    let sizes := xs.map (·.2.2)
    sizes.foldl (· + ·) 0 - sizes.foldl min sizes[0]!
  let total := table.fold (fun n _ xs => n + (xs.map (·.2.2)).foldl (· + ·) 0) 0
  IO.println s!"{theorems} theorems, {count} closed `have` statements, {table.size} distinct"
  IO.println s!"{repeated.size} proved more than once: {crossDecl.size} in several declarations, {crossMod.size} in several modules"
  IO.println s!"{total} proof nodes in all; proving each statement once saves {(repeated.map (saving ·.2)).foldl (· + ·) 0}"
  for (stmt, xs) in (repeated.qsort fun a b => saving a.2 > saving b.2).extract 0 25 do
    let s := " ".intercalate (((toString stmt).splitOn "\n").map (·.trimAscii.toString))
    IO.println s!"  {xs.size}× in {spread xs (·.2.1)} modules, {saving xs} nodes: {(s.take 140).toString}"
    let decls := (xs.map (·.1)).toList.eraseDups
    IO.println s!"      in {decls.length} declarations: {(decls.take 4).map toString}"
  return 0
