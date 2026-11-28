import Lean.Data.Json
import LeanPerf.DictionaryUnicode
import Std.Sync.Mutex

/-! Match the templates written by `scripts/ml/templates.py` in dictionary order. -/

open Lean System

namespace LeanPerf.Dictionary

private def whitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || [0x2028, 0x2029, 0x202F, 0x205F, 0x3000].contains n

private def identStart (c : Char) : Bool :=
  let kind := wordClass c
  c == '_' || kind == 1 || kind == 3

private def identRest (c : Char) : Bool :=
  wordClass c != 0 || c == '_' || "'!?".contains c ||
    ('₀' ≤ c && c ≤ '₉') || ('ₐ' ≤ c && c ≤ 'ₜ') || ('ᵢ' ≤ c && c ≤ 'ᵪ')

private def digit (c : Char) : Bool := wordClass c == 2

private def operatorEnd (s : String) (c : Char) (next : String.Pos.Raw) : String.Pos.Raw :=
  match c, next.get s with
  | ':', '=' | '|', '>' | '?', '_' | ':', ':' | '-', '>' | '<', '-' | '.', '.' | '=', '>' =>
    next.next s
  | '<', '|' | '<', ';' =>
    let last := next.next s
    if last.get s == '>' then last.next s else if next.get s == '|' then last else next
  | _, _ => next

private def tokenEnd (s : String) (start : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let c := start.get s
  let next := start.next s
  if identStart c then
    let mut stop := String.Pos.Raw.nextUntil s (!identRest ·) next
    while stop.get s == '.' do
      let part := stop.next s
      let first := part.get s
      if identStart first then
        stop := String.Pos.Raw.nextUntil s (!identRest ·) (part.next s)
      else if digit first then
        stop := String.Pos.Raw.nextUntil s (!digit ·) (part.next s)
      else break
    return stop
  if digit c then
    let stop := String.Pos.Raw.nextUntil s (!digit ·) next
    if stop.get s == '.' then
      let frac := stop.next s
      if digit (frac.get s) then
        return String.Pos.Raw.nextUntil s (!digit ·) (frac.next s)
    return stop
  return operatorEnd s c next

private structure Token where
  text : String
  start : String.Pos.Raw
  stop : String.Pos.Raw
  deriving Inhabited

private def tokens (s : String) : Array Token := Id.run do
  let mut start : String.Pos.Raw := ⟨0⟩
  let mut out := #[]
  while !start.atEnd s do
    if whitespace (start.get s) then
      start := String.Pos.Raw.nextUntil s (!whitespace ·) (start.next s)
    else
      let stop := tokenEnd s start
      out := out.push ⟨start.extract s stop, start, stop⟩
      start := stop
  return out

private def head (s : String) (speed : Bool) : String :=
  let start := String.Pos.Raw.nextUntil s (!whitespace ·) ⟨0⟩
  if start.atEnd s then "" else
    start.extract s (if speed then tokenEnd s start else String.Pos.Raw.nextUntil s whitespace start)

private def literal (tok : String) : Bool :=
  [":=", "at", "using", "with", "only", "by", "fun", "↦", "=>", "<;>", "·", "from", "in",
    "generalizing", "then", "else", "if", "show", "this", "?_",
    "rw", "rwa", "rewrite", "simp", "simpa", "simp_all", "dsimp", "simp_rw", "norm_num", "exact",
    "refine", "apply", "intro", "intros", "rintro", "obtain", "rcases", "cases", "induction", "have",
    "let", "set", "change", "unfold", "ext", "funext", "constructor", "use", "exists", "refine'",
    "linarith", "nlinarith", "positivity", "omega", "lia", "ring", "ring_nf", "field_simp", "field",
    "aesop", "grind", "rfl", "trivial", "decide", "tauto", "bound", "gcongr", "fun_prop", "congr",
    "convert", "calc", "subst", "specialize", "by_contra", "push_neg", "contrapose", "exfalso",
    "symm", "left", "right", "split_ifs", "filter_upwards", "choose", "lift", "norm_cast", "push_cast",
    "exact_mod_cast", "simpa?", "exact?", "apply?", "infer_instance", "continuity", "measurability",
    "abel", "module", "noncomm_ring", "nofun", "nomatch", "replace", "clear", "classical", "haveI",
    "letI", "suffices", "interval_cases", "fin_cases"].contains tok

private inductive Item where
  | lit (text : String)
  | hole (id : Nat)
  | wild
  deriving Inhabited

private def readItem (a : Array Json) : Except String Item := do
  match ← (a[0]?.getD Json.null).getStr? with
  | "l" => return .lit (← (a[1]?.getD Json.null).getStr?)
  | "h" => return .hole (← (a[1]?.getD Json.null).getNat?)
  | "w" => return .wild
  | tag => throw s!"unknown dictionary item {tag}"

private structure Template where
  patterns : Array (Array Item)
  merged : Array (Item × String)
  support : Int
  deriving Inhabited

private def readTemplate (line : String) : Except String Template := do
  let j ← Json.parse line
  let patterns ← j.getObjValAs? (Array (Array (Array Json))) "patterns"
  let merged ← j.getObjValAs? (Array (Array Json)) "merged"
  return {
    patterns := ← patterns.mapM (·.mapM readItem)
    merged := ← merged.mapM fun a => return (← readItem a, ← (a[2]?.getD Json.null).getStr?)
    support := ← j.getObjValAs? Int "support" }

private initialize cache : Std.Mutex (Std.HashMap String (Except String (Array Template))) ←
  Std.Mutex.new {}

private def load (path : String) : IO (Array Template) := do
  if path.isEmpty then return #[]
  let result ← cache.atomically do
    if let some result := (← get)[path]? then return result
    let result ← try
      if ← FilePath.pathExists path then
        let contents ← IO.FS.readFile path
        let contents := (contents.replace "\r\n" "\n").replace "\r" "\n"
        pure (contents.lines.toArray.mapM fun line => readTemplate line.toString)
      else pure (.ok #[])
    catch e => pure (.error e.toString)
    modify (·.insert path result)
    return result
  IO.ofExcept result

/-- Locate the checkout containing the executable's default dictionaries and scripts. -/
def checkout : IO (Option FilePath) :=
  return (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)

/-- Resolve a dictionary path using the same environment settings as `scripts/pair-dict`. -/
def path (speed : Bool) : IO String := do
  let (var, name) := if speed then ("LEANPERF_SPEED_DICT", "speedups.jsonl")
    else ("LEANPERF_PAIR_DICT", "contractions.jsonl")
  if let some path ← IO.getEnv var then return path
  return ((← checkout).map fun root => (root / "data" / name).toString).getD ""

private structure Step where
  source : String
  tokens : Array Token
  names : Array String
  deriving Inhabited

private structure Binding where
  names : Array String
  source : String

private abbrev Bindings := Std.HashMap Nat Binding

/-- Visit matches depth first, trying shorter balanced spans before longer ones. -/
private partial def matchTemplate (t : Template) (steps : Array Step)
    (j k i : Nat) (bindings : Bindings) (out : Array String) : Array String := Id.run do
  if j == steps.size then
    let some text := t.merged.foldlM (m := Option) (init := "") fun text (item, ws) => do
      let part ← match item with
        | .lit word => some word
        | .hole id => (bindings[id]?).map (·.source)
        | .wild => none
      return text ++ ws ++ part
      | return out
    return if out.contains text then out else out.push text
  let step := steps[j]!
  let pat := t.patterns[j]!
  if k == pat.size then
    return if i == step.names.size then matchTemplate t steps (j + 1) 0 0 bindings out else out
  if step.names.size - i < pat.size - k then return out
  let item := pat[k]!
  if let .lit word := item then
    return if step.names[i]! == word then matchTemplate t steps j (k + 1) (i + 1) bindings out else out
  let hole := match item with | .hole id => some id | _ => none
  if let some want := hole.bind (bindings[·]?) then
    let stop := i + want.names.size
    return if step.names.extract i stop == want.names then
      matchTemplate t steps j (k + 1) stop bindings out else out
  let mut out := out
  let mut depth := 0
  for pos in [i : step.names.size - (pat.size - k - 1)] do
    let word := step.names[pos]!
    if ["(", "[", "{", "⟨", "⦃", "⟪"].contains word then depth := depth + 1
    if [")", "]", "}", "⟩", "⦄", "⟫"].contains word then
      if depth == 0 then break
      depth := depth - 1
    if depth != 0 then continue
    let stop := pos + 1
    let b := hole.elim bindings fun id =>
      let source := step.tokens[i]!.start.extract step.source step.tokens[pos]!.stop
      bindings.insert id ⟨step.names.extract i stop, source⟩
    out := matchTemplate t steps j (k + 1) stop b out
    if out.size >= 4 then break
  return out

private def novel (t : Template) (shown : Std.HashSet String) (speed : Bool) : Bool :=
  (t.merged.extract (if speed then 1 else 0) t.merged.size).any fun (item, _) =>
    match item with
    | .lit word =>
      let c := (⟨0⟩ : String.Pos.Raw).get word
      (c == '_' || wordClass c == 1) && !literal word && !shown.contains word
    | _ => false

private def glueHead (s : String) : String :=
  ((s.dropWhile whitespace).takeWhile (fun c => wordClass c != 0 || "_'?!.".contains c)).toString

private def glued (heads : Array String) (answer : String) : Bool :=
  let parts := (answer.replace "<;>" ";").splitOn ";"
  parts.length == heads.size && (parts.zip heads.toList).all fun (part, expected) =>
    glueHead part == expected

private def passesHead (heads : Array String) (t : Template) : Bool := Id.run do
  if t.patterns.size != heads.size then return false
  for i in [:heads.size] do
    if let some (Item.lit word) := t.patterns[i]![0]? then
      if word != heads[i]! then return false
  return true

/-- A matcher holds the loaded dictionary and settings for one kind of request. -/
structure Matcher where private mk ::
  private templates : Array Template
  private speed : Bool
  private limit : Int
  private least : Int
  deriving Inhabited

private def parseInteger (text : String) : Option Int := do
  let space (c : Char) := whitespace c && !(28 ≤ c.toNat && c.toNat ≤ 31)
  let digits := (text.dropWhile space).dropEndWhile space
  let negative := digits.startsWith '-'
  let digits := if negative || digits.startsWith '+' then digits.drop 1 else digits
  let mut number := 0
  let mut needsDigit := true
  for c in digits.toString.toList do
    if c == '_' && !needsDigit then
      needsDigit := true
    else if digit c then
      -- Runs of Unicode decimal digits consist of consecutive sets of ten.
      let mut first := c.toNat
      while digit (Char.ofNat (first - 1)) do first := first - 1
      number := number * 10 + (c.toNat - first) % 10
      needsDigit := false
    else return ← none
  if needsDigit then return ← none
  return if negative then -(number : Int) else number

private def setting (var : String) (fallback : Int) : IO Int := do
  let some text ← IO.getEnv var | return fallback
  let some n := parseInteger text | throw <| IO.userError s!"invalid integer in {var}"
  return n

/-- Load the relevant dictionary once and read the candidate limit and minimum support. -/
def matcher (speed : Bool) : IO Matcher := do
  let limit ← setting "LEANPERF_PAIR_DICT_N" 8
  let least ← setting "LEANPERF_PAIR_DICT_MIN" 2
  return ⟨← load (← path speed), speed, limit, least⟩

/-- Return the dictionary candidates for these steps in the order the templates produce them. -/
def Matcher.candidates (m : Matcher) (source : Array String) : Array String := Id.run do
  if m.limit == 0 then return #[]
  let heads := source.map (head · m.speed)
  let gluedHeads := if m.speed then #[] else source.map glueHead
  let mut prepared := none
  let mut out := #[]
  for t in m.templates do
    unless passesHead heads t do continue
    if prepared.isNone then prepared := some (prepare source)
    let some (steps, shown) := prepared | continue
    if t.support < m.least && novel t shown m.speed then continue
    for c in matchTemplate t steps 0 0 0 {} #[] do
      if !out.contains c && (m.speed || (!c.contains '\n' && !glued gluedHeads c)) then
        out := out.push c
    if (out.size : Int) >= m.limit then break
  return out.extract 0 (if m.limit < 0 then out.size - m.limit.natAbs else m.limit.toNat)
where
  prepare (source : Array String) : Array Step × Std.HashSet String := Id.run do
    let steps := source.map fun s =>
      let ts := tokens s
      { source := s, tokens := ts, names := ts.map (·.text) }
    let shown := steps.foldl (fun seen s => s.names.foldl (·.insert ·) seen) {}
    return (steps, shown)

/-- Answer a JSON request using only the native dictionary. -/
def requestCandidates (req : Json) : IO (Array String) := do
  let speed := (req.getObjValAs? String "kind").toOption == some "speed"
  let steps := (req.getObjValAs? (Array String) "steps").toOption.getD #[]
  let steps := if steps.isEmpty then
    #["first", "second"].map fun field => (req.getObjValAs? String field).toOption.getD ""
    else steps
  return (← matcher speed).candidates steps

end LeanPerf.Dictionary
