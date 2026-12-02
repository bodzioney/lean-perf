import LeanPerf.Cli
import LeanPerf.SyntaxDedup

/-! Integration tests: run with `lake test`. Each test runs the `leanperf` executable on a copy of a
fixture and checks its output and its effect on the files. -/

open Lean System LeanPerf

structure Out where
  code : UInt32
  out : String
  err : String

def root : IO FilePath := IO.currentDir
def exe : IO FilePath := return (← root) / ".lake" / "build" / "bin" / "leanperf"

/-- Run LeanPerf. Its proposers are off unless `env` turns them on, so that what a test expects
    does not depend on the dictionary that comes with LeanPerf. -/
def run (args : Array String) (cwd : Option FilePath := none) (input? : Option String := none)
    (env : Array (String × Option String) := #[("LEANPERF_PAIR_MODEL", some "")]) : IO Out := do
  let o ← IO.Process.output { cmd := (← exe).toString, args, cwd := (← cwd.getDM root), env } input?
  return { code := o.exitCode, out := o.stdout, err := o.stderr }

def sh (cmd : String) (args : Array String) (cwd : FilePath) : IO Out := do
  let o ← IO.Process.output { cmd, args, cwd }
  return { code := o.exitCode, out := o.stdout, err := o.stderr }

def has (hay needle : String) : Bool := (hay.splitOn needle).length > 1
def count (hay needle : String) : Nat := (hay.splitOn needle).length - 1

def check (cond : Bool) (msg : String) : IO Unit := unless cond do throw <| IO.userError msg
def checkNot (cond : Bool) (msg : String) : IO Unit := check (!cond) msg
def ok (o : Out) : IO Unit := check (o.code == 0) s!"exit {o.code}\n{o.err}"
def hasErr (o : Out) (s : String) : IO Unit := check (has o.err s) s!"stderr lacks {s.quote}\n{o.err}"
def hasOut (o : Out) (s : String) : IO Unit := check (has o.out s) s!"stdout lacks {s.quote}\n{o.out}"

partial def copyTree (src dst : FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if e.fileName == ".lake" then continue
    if ← e.path.isDir then copyTree e.path (dst / e.fileName)
    else IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)

def withTemp (f : FilePath → IO α) : IO α := do
  let d ← IO.FS.createTempDir
  try f (← IO.FS.realPath d) finally IO.FS.removeDirAll d

/-- A copy of the dedup fixture project, with nothing built. -/
def withFixture (f : FilePath → IO α) : IO α := withTemp fun d => do
  let r := d / "fixture"
  copyTree ((← root) / "tests" / "dedup") r
  f r

def lsp (msgs : Array Json) (cwd : Option FilePath := none) : IO (UInt32 × Array Json) := do
  let child ← IO.Process.spawn { cmd := (← exe).toString, args := #["--lsp"], cwd := (← cwd.getDM root),
                                 stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let s := IO.FS.Stream.ofHandle stdin
  for m in msgs do Cli.writeMessage s m
  let _ := stdin  -- dropped here: closes the server's input
  let out := IO.FS.Stream.ofHandle child.stdout
  let mut replies := #[]
  repeat
    let some m ← Cli.readMessage out | break
    replies := replies.push m
  return (← child.wait, replies)

def msg (method : String) (params : Json) (id? : Option Nat := none) : Json :=
  Json.mkObj ([("method", toJson method), ("params", params)] ++ (id?.map fun i => [("id", toJson i)]).getD [])

def get (j : Json) (path : List String) : Json := path.foldl (fun j k => (j.getObjVal? k).toOption.getD Json.null) j

/-! ## Syntax rules -/

def checkedPreview : IO Unit := do
  let f := (← root) / "tests" / "Examples.lean"
  let original ← IO.FS.readBinFile f
  let r ← run #["--check", f.toString]
  ok r; hasErr r "3 edits"; hasOut r "+  have hObtained' := f"
  check ((← IO.FS.readBinFile f) == original) "file changed"

def staticApplyNeverLoadsTheProject : IO Unit := withTemp fun d => do
  let marker := d / "executed"
  IO.FS.writeFile (d / "lean-toolchain") "intentionally-unavailable"
  IO.FS.writeFile (d / "lakefile.lean") "invalid project configuration"
  let f := d / "Example.lean"
  let src := ("import Missing.Dependency\n#eval IO.FS.writeFile \"" ++ marker.toString ++ "\" \"ran\"\n" ++
    "/- example (x : Nat) : x = x := by simp -/\n" ++
    "def quoted := \"example (x : Nat) : x = x := by simp\"\n" ++
    "example (𝒳 : Nat) : 𝒳 = 𝒳 := by simp\n" ++
    "example (x : Nat) : 0 + x = x := by simp\n" ++
    "example (x : Nat) : x = x := by\n  first | simp | rfl\n" ++
    "example (h : True) : True := by simpa using h\n")
  let original := "\r\n".intercalate (src.splitOn "\n")
  IO.FS.writeFile f original
  let r ← run #["--apply", "--rules", "simpRfl", d.toString] d
  ok r
  let expected := "𝒳 := by rfl".intercalate (original.splitOn "𝒳 := by simp")
  check ((← IO.FS.readFile f) == expected) s!"unexpected result:\n{← IO.FS.readFile f}"
  checkNot (← marker.pathExists) "project code ran"
  let again ← run #["--rules", "simpRfl", f.toString] d
  ok again; check (again.out == "") again.out

def reflexivityTerm : IO Unit := withTemp fun d => do
  let path := d / "Reflexive.lean"
  let src := "example (n : Nat) : n = n := by\n  rfl\nexample (n : Nat) : n = n := by /- keep -/ rfl\n" ++
    "example (P : Prop) : P ↔ P := by rfl\n"
  IO.FS.writeFile path src
  let r ← run #["--rules", "rflTerm", "--shorter", "--check", "--apply", path.toString]
  ok r
  check ((← IO.FS.readFile path) == "rfl".intercalate (src.splitOn "by\n  rfl")) (← IO.FS.readFile path)

def failedCheckPreservesSource : IO Unit := withTemp fun d => do
  let f := d / "Broken.lean"
  IO.FS.writeFile f "example (x : Nat) : x = x := by simp\nexample : False := by exact True.intro\n"
  let original ← IO.FS.readBinFile f
  let r ← run #["--apply", "--check", f.toString]
  check (r.code != 0) "check passed"; hasErr r "Lake check failed"
  check ((← IO.FS.readBinFile f) == original) "file changed"

def languageServer : IO Unit := do
  let body := "example (𝒳 : Nat) : 𝒳 = 𝒳 := by simp\n"
  let uri := "file:///unsaved%20proof.lean"
  let doc := Json.mkObj [("uri", uri)]
  let col : Nat := ((body.splitOn "simp")[0]!).foldl (fun (n : Nat) c => n + if c.toNat > 0xFFFF then 2 else 1) 0
  let caret := Json.mkObj [("line", (0 : Nat)), ("character", col)]
  let params := Json.mkObj [("textDocument", doc), ("range", Json.mkObj [("start", caret), ("end", caret)]),
    ("context", Json.mkObj [("diagnostics", Json.arr #[])])]
  let fixAll := Json.mkObj [("textDocument", doc), ("range", Json.mkObj [("start", caret), ("end", caret)]),
    ("context", Json.mkObj [("only", Json.arr #["source.fixAll"]), ("diagnostics", Json.arr #[])])]
  let (code, out) ← lsp #[
    msg "initialize" (Json.mkObj [("capabilities", Json.mkObj [("workspace", Json.mkObj [("workspaceEdit",
      Json.mkObj [("documentChanges", true)])])]), ("initializationOptions", Json.mkObj [("rules", Json.arr #["simpRfl"])])]) (some 1),
    msg "initialized" (Json.mkObj []),
    msg "textDocument/didOpen" (Json.mkObj [("textDocument", Json.mkObj [("uri", uri), ("version", (1 : Nat)),
      ("languageId", "lean"), ("text", body)])]),
    msg "textDocument/codeAction" params (some 2),
    msg "textDocument/codeAction" fixAll (some 3),
    msg "workspace/didChangeConfiguration" (Json.mkObj [("settings", Json.mkObj [("leanPerf", Json.mkObj [("enabled", false)])])]),
    msg "textDocument/codeAction" params (some 4),
    msg "workspace/didChangeConfiguration" (Json.mkObj [("settings", Json.mkObj [("leanPerf", Json.mkObj [("enabled", true)])])]),
    msg "textDocument/didChange" (Json.mkObj [("textDocument", Json.mkObj [("uri", uri), ("version", (2 : Nat))]),
      ("contentChanges", Json.arr #[Json.mkObj [("text", "rfl".intercalate (body.splitOn "simp"))]])]),
    msg "textDocument/codeAction" params (some 5),
    msg "textDocument/didClose" (Json.mkObj [("textDocument", doc)]),
    msg "shutdown" Json.null (some 6),
    msg "exit" Json.null]
  check (code == 0) s!"exit {code}"
  let reply (i : Nat) := ((out.find? fun m => get m ["id"] == toJson i).map (get · ["result"])).getD Json.null
  let notes := out.filter fun m => (get m ["id"]).isNull
  check (get (reply 1) ["capabilities", "positionEncoding"] == "utf-16") "encoding"
  let diag := ((get notes[0]! ["params", "diagnostics"]).getArr?.toOption.getD #[])[0]!
  check (get diag ["code"] == "simpRfl") "code"
  check (get diag ["range", "start"] == caret) "caret"
  let some #[quick, fixAll'] := (reply 2).getArr?.toOption | throw <| IO.userError s!"actions {reply 2}"
  check (get quick ["kind"] == "quickfix") "kind"
  let change := ((get quick ["edit", "documentChanges"]).getArr?.toOption.getD #[])[0]!
  check (get change ["textDocument"] == Json.mkObj [("uri", uri), ("version", (1 : Nat))]) "versioned"
  check (get change ["edits"] == Json.arr #[Json.mkObj [("range", get diag ["range"]), ("newText", "rfl")]]) "edits"
  check (reply 3 == Json.arr #[fixAll']) "fixAll"
  check (reply 4 == Json.arr #[]) "disabled"
  check (reply 5 == Json.arr #[]) "fixed"
  check (get notes.back! ["params", "diagnostics"] == Json.arr #[]) "closed"

/-! ## Skeleton builds -/

def native (r : FilePath) (args : Array String) : IO Out := run (#["--project"] ++ args) r

def cacheReuse : IO Unit := withFixture fun r => do
  let src := r / "Fixture"
  IO.FS.writeFile (src / "Leaf.lean") "import Fixture.Other\nimport Fixture.Twin\n"
  IO.FS.writeFile (src / "Alone.lean") "def alone := 0\n"
  let build (hits misses : Nat) (jobs := 2) : IO Unit := do
    let o ← native r #["--build-only", s!"--jobs={jobs}", "Fixture"]
    ok o; hasErr o s!"{hits} reused, {misses} built"
  build 0 6; build 6 0 (jobs := 1)
  let base := src / "Base.lean"
  -- Change the content but keep the modification time.
  let _ ← sh "cp" #["-p", base.toString, (r / "stamp").toString] r
  IO.FS.writeFile base ((← IO.FS.readFile base) ++ "\n-- input content changed\n")
  let _ ← sh "touch" #["-r", (r / "stamp").toString, base.toString] r
  build 1 5; build 6 0
  let config := r / "lakefile.toml"
  IO.FS.writeFile config ("autoImplicit = true".intercalate ((← IO.FS.readFile config).splitOn "autoImplicit = false"))
  build 0 6
  checkNot (← (r / ".lake" / "build").pathExists) "Lake built"

def failedSkeletonRetried : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Other.lean"
  for (src, reason) in [("import Fixture.Base\ndef bad := missingName\n", "missingName"),
                        ("import Fixture.Other\n", "cyclic project import")] do
    IO.FS.writeFile path src
    let o ← native r #["--build-only", path.toString]
    check (o.code != 0) "succeeded"; hasErr o reason
  for e in ← (r / ".lake" / "leanperf" / "objects").readDir do
    checkNot (has e.fileName ".tmp-") s!"leftover {e.fileName}"
  IO.FS.writeFile path "import Fixture.Base\ndef fixed := 1\n"
  let o ← native r #["--build-only", path.toString]
  ok o; hasErr o "1 reused, 1 built"

def moduleParts : IO Unit := withFixture fun r => do
  IO.FS.writeFile (r / "Fixture" / "Provider.lean") "module\npublic import Lean\npublic meta def probe : Nat := 7\n"
  IO.FS.writeFile (r / "Fixture" / "Consumer.lean")
    "module\npublic meta import Fixture.Provider\nrun_cmd unless probe == 7 do throwError \"wrong value\"\n"
  for hits in [0, 2] do
    let o ← native r #["--build-only", "Fixture/Consumer.lean"]
    ok o; hasErr o s!"{hits} reused"
  checkNot (← (r / ".lake" / "build").pathExists) "Lake built"

def workersOverlap : IO Unit := withFixture fun r => do
  let mut paths := #[]
  for (name, peer) in [("Left", "Right"), ("Right", "Left")] do
    let p := r / s!"{name}.lean"
    IO.FS.writeFile p (s!"import Lean\nrun_cmd do\n  IO.FS.writeFile \"{name}.started\" \"\"\n" ++
      s!"  for _ in [:500] do\n    if ← System.FilePath.pathExists \"{peer}.started\" then return\n" ++
      "    IO.sleep 20\n  throwError \"independent module never started\"\n")
    paths := paths.push p.toString
  ok (← native r (#["--jobs=2", "--build-only"] ++ paths))
  for n in ["Left", "Right"] do IO.FS.removeFile (r / s!"{n}.started")
  let o ← native r (#["--jobs=1", "--build-only"] ++ paths)
  ok o; hasErr o "2 reused, 0 built"
  for n in ["Left", "Right"] do checkNot (← (r / s!"{n}.started").pathExists) "elaborated again"

def concurrentColdBuilds : IO Unit := withFixture fun r => do
  ok (← sh "lake" #["--no-build", "env", "true"] r)
  let args := #["--project", "--build-only", "--jobs=2", "Fixture"]
  let first ← IO.Process.spawn { cmd := (← exe).toString, args, cwd := r, stdout := .piped, stderr := .piped }
  let second ← run args r
  let firstErr ← first.stderr.readToEnd
  check ((← first.wait) == 0) firstErr
  ok second
  let again ← native r #["--build-only", "Fixture"]
  ok again; hasErr again "4 reused, 0 built"
  check ((← (r / ".lake" / "leanperf" / "objects").readDir).size == 4) "objects"

/-! ## Duplicate theorems -/

def relativeIndices : IO Unit := do
  let key (name src : String) : String :=
    let s := src.toList.toArray
    (SyntaxDedup.canonical #[(some name, some #["T"])] ((SyntaxDedup.tokenize s).map (·.1))).1
  let shadow := key "x" "H (fun (x : F x) => let y := x; y)"
  check (shadow == key "a" "H (fun (b : F a) => let c := b; c)") shadow
  check (has shadow "F #0") shadow
  check (has shadow ":= #0 ; #0") shadow
  check (shadow != key "a" "H (fun (b : F a) => let c := a; c)") "let value"
  check (shadow != key "a" "H (fun (b : F a) => let c := b; b)") "let body"
  check (shadow != key "a" "G (fun (b : F a) => let c := b; c)") "head"

def deBruijnShadowing : IO Unit := withFixture fun r => do
  let src := r / "Fixture"
  IO.FS.writeFile (src / "Relation.lean") "axiom Holds : (Nat → Nat → Nat) → Prop\naxiom witness (f) : Holds f\n"
  IO.FS.writeFile (src / "Original.lean") ("import Fixture.Relation\n" ++
    "theorem original : Holds (fun x => fun y => x) := witness _\n" ++
    "theorem inner : Holds (fun x => fun x => x) := witness _\n")
  IO.FS.writeFile (src / "Renamed.lean") ("import Fixture.Relation\n" ++
    "theorem outerCopy : Holds (fun a => fun b => a) := witness _\n" ++
    "theorem innerCopy : Holds (fun a => fun b => b) := witness _\n")
  let paths := #["Fixture/Original.lean", "Fixture/Renamed.lean"]
  for mode in ["syntax", "elaborate"] do
    let (o, report) ← if mode == "syntax" then do
        let o ← run (#["--dedup-pass", mode] ++ paths) r; pure (o, o.err)
      else do
        let o ← native r (#["--no-general", "--jobs=2"] ++ paths)
        let again ← native r (#["--no-general", "--jobs=1"] ++ paths.reverse)
        check (again.out == o.out) "nondeterministic"; hasErr again "3 reused, 0 built"
        pure (o, o.out)
    ok o
    check (has report "outerCopy restates original") report
    check (has report "innerCopy restates inner") report
    checkNot (has report "innerCopy restates original") report
    checkNot (has report "outerCopy restates inner") report

def shorterKeepsShrinking : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Shorten.lean"
  let small := "theorem small (n m : Nat) : n + m = m + n := by omega\n"
  let long := "theorem long (n m : Nat) : n + m = m + n := by\n" ++
    "  have commutative : n + m = m + n := Nat.add_comm n m\n  exact commutative\n"
  IO.FS.writeFile path (small ++ long)
  let o ← run #["--dedup-pass", "elaborate", "--jobs", "1", "--shorter", "--check", "--apply", path.toString] r
  ok o
  let t ← IO.FS.readFile path
  check (has t small && !(has t "have commutative")) t
  check (count o.err "1 edits" == 1) o.err

def unbuiltProject : IO Unit := withFixture fun r => do
  let o ← run #["--dedup", "Fixture"] r
  ok o
  for s in ["elaborating 4 skeletons", "Fixture/Use.lean:3:9: duplicate: my_add_comm restates Nat.add_comm\n",
      "my_lt_le restates (with arguments reordered) Nat.lt_of_lt_of_le\n",
      "wrap_sum restates (with arguments reordered) wrap_two\n",
      "wrap_self restates wrap_refl, which this module does not import",
      "wrap_zero restates wrap_hidden, which is private to another module\n", "wrap_succ restates wrap_one\n",
      "wrap_refl restates wrap_self, which this module does not import", "wrap_mul is a special case of wrap_self\n",
      "Fixture/Twin.lean:4:17: duplicate: wrap_hidden restates wrap_hidden, which is private to another module\n",
      "Fixture/Base.lean:5:17: duplicate: wrap_hidden restates wrap_hidden, which is private to another module\n"] do
    hasErr o s
  check (has o.err "specialCase: two_eq is a special case of Nat.add_one\n" ||
         has o.err "specialCase: two_eq is a special case of Nat.one_add\n") o.err
  for s in ["PANIC", "wrap_one restates", "Base.lean:3:", "wrap_iff"] do checkNot (has o.err s) s!"unexpected {s}"
  for s in ["+theorem my_add_comm (n m : Nat) : n + m = m + n := @Nat.add_comm n m\n",
      "+theorem my_lt_le (a b c : Nat) (h₂ : b ≤ c) (h₁ : a < b) : a < c := @Nat.lt_of_lt_of_le a b c h₁ h₂\n",
      "Wrap (x + y) := @wrap_two x y h k\n", "Wrap (a * 2) := @wrap_self _\n", "Wrap (k + 1) := @wrap_one k hk\n",
      "∀ m, n + m = m + n := by intro m; exact @Nat.add_comm n m\n",
      "a < c := by intro _ _; exact @my_lt_le a b c (by assumption) (by assumption)\n"] do
    hasOut o s
  checkNot (has o.out "+theorem wrap_self") o.out
  check (has o.out "n + m := by intro m n; exact @Nat.add_comm m n\n" ||
         has o.out "n + m := by intro m n; exact @comm_after m n\n") o.out

def syntacticPass : IO Unit := withFixture fun r => do
  let o ← run #["--dedup-pass", "syntax", "Fixture"] r
  ok o; check (o.out == "") o.out
  let found := ((o.err.splitOn "\n").filter (has · ": syntacticDuplicate: ")).map fun l =>
    ": ".intercalate (((l.splitOn ": ").drop 2))
  let expected := ["wrap_hidden restates wrap_hidden, which is private to another module",
    "wrap_hidden restates wrap_hidden, which is private to another module",
    "wrap_refl restates wrap_self, which this module does not import",
    "wrap_self restates wrap_refl, which this module does not import",
    "wrap_sum restates (with arguments reordered) wrap_two",
    "wrap_zero restates wrap_hidden, which is private to another module",
    "wrap_succ restates wrap_one", "lt_le_after restates my_lt_le"].map (· ++ " (matched by syntax)")
  let sort (l : List String) := (l.toArray.qsort (· < ·)).toList
  check (sort found == sort expected) s!"{found}"
  checkNot (← (r / ".lake").pathExists) "Lake ran"

def autoFallsBack : IO Unit := withFixture fun r => do
  IO.FS.writeFile (r / "Fixture" / "Orphan.lean") ("import Missing.Dependency\nimport Fixture.Base\n\n" ++
    "theorem wrap_pair (c d : Nat) (h : Wrap c) (k : Wrap d) : Wrap (c + d) := rfl\n")
  let o ← run #["--dedup", "Fixture/Orphan.lean"] r
  ok o
  hasErr o "Missing.Dependency is not built; using the syntactic pass"
  hasErr o "Fixture/Orphan.lean:4:9: syntacticDuplicate: wrap_pair restates wrap_two (matched by syntax)\n"

def syntacticRunsNothing : IO Unit := withTemp fun d => do
  let marker := d / "executed"
  IO.FS.writeFile (d / "lean-toolchain") "intentionally-unavailable"
  IO.FS.writeFile (d / "lakefile.lean") "invalid project configuration"
  IO.FS.writeFile (d / "Example.lean") ("import Missing.Dependency\n#eval IO.FS.writeFile \"" ++ marker.toString ++
    "\" \"ran\"\n/-- A doc comment with theorem syntax: theorem fake (n : Nat) : n = n -/\n" ++
    "theorem first {α : Type u} (xs : List α) : xs ++ [] = xs := by simp\n" ++
    "theorem second.{v} {β : Type v} (ys : List β) : ys ++ [] = ys := List.append_nil ys\n")
  let o ← run #["--dedup", "Example.lean"] d
  ok o; hasErr o "differs from LeanPerf's"
  hasErr o "Example.lean:5:9: syntacticDuplicate: second restates first (matched by syntax)"
  checkNot (has o.err "fake") o.err
  checkNot (← marker.pathExists) "project code ran"

def checkedApplyWithoutBuild : IO Unit := withFixture fun r => do
  let use := r / "Fixture" / "Use.lean"
  let o ← run #["--dedup", "--check", "--apply", use.toString] r
  ok o; hasErr o "importing 0 built, elaborating 2 skeletons"
  let t ← IO.FS.readFile use
  check (has t "Wrap (k + 1) := @wrap_one k hk\n" && has t ":= by intro m; exact @Nat.add_comm n m\n") t
  checkNot (← (r / ".lake" / "build").pathExists) "Lake built"

def checkRejectsWrongProof : IO Unit := withFixture fun r => do
  let use := r / "Fixture" / "Use.lean"
  let text ← IO.FS.readFile use
  let wrong := ":= @Nat.le_refl _".intercalate (text.splitOn ":= by omega")
  let request (source : String) := (Json.mkObj [
    ("path", toJson use.toString), ("text", toJson source), ("check", toJson true)]).compress ++ "\n"
  let o ← run #["--project", "--serve", use.toString] r (some (request text ++ request wrong))
  ok o
  let [valid, invalid] := o.out.trimAscii.toString.splitOn "\n" | throw <| IO.userError o.out
  let errors (line : String) := IO.ofExcept <| (Json.parse line) >>= (·.getObjValAs? (Array String) "errors")
  check (← errors valid).isEmpty valid
  let es ← errors invalid
  check (es.size == 1 && es[0]!.startsWith "6:") invalid

def checkedApplyWithBuild : IO Unit := withFixture fun r => do
  ok (← sh "lake" #["build"] r)
  let use := r / "Fixture" / "Use.lean"
  let o ← run #["--dedup", "--check", "--apply", use.toString] r
  ok o; hasErr o "importing 1 built, elaborating 1 skeletons"
  let t ← IO.FS.readFile use
  for s in ["n + m = m + n := @Nat.add_comm n m\n", "Wrap (x + y) := @wrap_two x y h k\n",
            "Wrap (k + 1) := @wrap_one k hk\n", "theorem wrap_self (n : Nat) : Wrap n := rfl\n"] do
    check (has t s) s!"lacks {s}\n{t}"
  let again ← run #["--dedup", use.toString] r
  check (again.out == "") again.out

/-- A checkout rewrites a source without changing it. Its `.olean` is then older than the source, but
    Lake's hashes show it is current, so it is imported rather than replaced by a skeleton. -/
def touchedSourceStillBuilt : IO Unit := withFixture fun r => do
  ok (← sh "lake" #["build"] r)
  let base := r / "Fixture" / "Base.lean"
  -- Rewrite the dependency with the same text, a second later than its `.olean`.
  ok (← sh "sleep" #["1"] r)
  IO.FS.writeFile base (← IO.FS.readFile base)
  let o ← run #["--dedup", (r / "Fixture" / "Use.lean").toString] r
  ok o; hasErr o "importing 1 built, elaborating 1 skeletons"

def lspSyntax : IO Unit := withFixture fun r => do
  let use := r / "Fixture" / "Use.lean"
  let text := (← IO.FS.readFile use) ++ "\ntheorem wrap_pair (c d : Nat) (h : Wrap c) (k : Wrap d) : Wrap (c + d) := rfl\n"
  let uri := s!"file://{use}"
  let (code, out) ← lsp #[
    msg "initialize" (Json.mkObj [("rootUri", toJson s!"file://{r}"), ("capabilities", Json.mkObj []),
      ("initializationOptions", Json.mkObj [("dedup", "syntax"), ("rules", Json.arr #[])])]) (some 1),
    msg "textDocument/didOpen" (Json.mkObj [("textDocument", Json.mkObj [("uri", toJson uri), ("version", (1 : Nat)),
      ("languageId", "lean"), ("text", toJson text)])]),
    msg "shutdown" Json.null (some 2), msg "exit" Json.null] r
  check (code == 0) s!"exit {code}"
  let msgs := out.filterMap fun m => do
    guard (get m ["method"] == "textDocument/publishDiagnostics")
    (get m ["params", "diagnostics"]).getArr?.toOption
  let all := msgs.foldl (· ++ ·) #[] |>.map (get · ["message"])
  check (all.contains "wrap_pair restates wrap_two (matched by syntax)") s!"{all}"
  checkNot (← (r / ".lake").pathExists) "Lake ran"

def lspElaborated : IO Unit := withFixture fun r => do
  let use := r / "Fixture" / "Use.lean"
  let uri := s!"file://{use}"
  -- Unsaved, and the same as an earlier theorem in its module without reordering.
  let text := ("theorem wrap_add_comm (y x : Nat) (k : Wrap y) (h : Wrap x) :\n    Wrap (x + y) := rfl\n\ntheorem wrap_mul").intercalate
    ((← IO.FS.readFile use).splitOn "theorem wrap_mul")
  let child ← IO.Process.spawn { cmd := (← exe).toString, args := #["--lsp"], cwd := r,
                                 stdin := .piped, stdout := .piped, stderr := .inherit }
  let input := IO.FS.Stream.ofHandle child.stdin
  let output := IO.FS.Stream.ofHandle child.stdout
  let receive (p : Json → Bool) : IO Json := do
    repeat
      let some m ← Cli.readMessage output | break
      if p m then return m
    throw <| IO.userError "server stopped"
  Cli.writeMessage input <| msg "initialize" (Json.mkObj [("rootUri", toJson s!"file://{r}"), ("capabilities", Json.mkObj []),
    ("initializationOptions", Json.mkObj [("dedup", true), ("rules", Json.arr #["simpRfl"])])]) (some 1)
  let _ ← receive (get · ["id"] == toJson 1)
  Cli.writeMessage input <| msg "textDocument/didOpen" (Json.mkObj [("textDocument", Json.mkObj [("uri", toJson uri),
    ("version", (1 : Nat)), ("languageId", "lean"), ("text", toJson text)])])
  let d ← receive fun m => get m ["method"] == "textDocument/publishDiagnostics" &&
    (get m ["params", "diagnostics"]).getArr?.toOption.any (·.size > 0)
  check (get d ["params", "version"] == toJson 1) "version"
  let diags := (get d ["params", "diagnostics"]).getArr?.toOption.getD #[]
  let some added := diags.find? fun x => (get x ["message"]).getStr?.toOption.any (·.startsWith "wrap_add_comm ")
    | throw <| IO.userError s!"{diags}"
  check (get added ["message"] == "wrap_add_comm restates wrap_sum") s!"{added}"
  check (get added ["severity"] == toJson 3 && get added ["code"] == "duplicate") s!"{added}"
  let caret := get added ["range", "start"]
  Cli.writeMessage input <| msg "textDocument/codeAction" (Json.mkObj [("textDocument", Json.mkObj [("uri", toJson uri)]),
    ("range", Json.mkObj [("start", caret), ("end", caret)]), ("context", Json.mkObj [("diagnostics", Json.arr #[])])]) (some 2)
  let a ← receive (get · ["id"] == toJson 2)
  let some #[action] := (get a ["result"]).getArr?.toOption | throw <| IO.userError s!"{a}"
  check (get action ["title"] == "Prove with wrap_sum") s!"{action}"
  let edits := (get action ["edit", "changes", uri]).getArr?.toOption.getD #[]
  check (edits.size == 1 && get edits[0]! ["newText"] == ":= @wrap_sum y x k h") s!"{edits}"
  Cli.writeMessage input <| msg "shutdown" Json.null (some 3)
  let _ ← receive (get · ["id"] == toJson 3)
  Cli.writeMessage input <| msg "exit" Json.null
  check ((← child.wait) == 0) "exit code"

/-! ## Cheaper tactics -/

def tactics : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Tactics.lean"
  IO.FS.writeFile path ("set_option maxHeartbeats 400000 in\ntheorem a (xs : List Nat) : (xs ++ []).length = xs.length := by simp\n\n" ++
    "theorem d (xs ys : List Nat) (h : xs = ys) : (xs ++ []).length = ys.length := by simpa using congrArg List.length h\n" ++
    "theorem e (a b : Nat) (h : a = b) : a + 0 = b := by erw [Nat.add_zero, h]\n" ++
    "theorem g (a b : Nat) (h : a < b) : a + 1 ≤ b := by grind\n")
  let o ← run #["--tactics", "--min-saving", "0", "--check", "--apply", path.toString] r
  ok o
  hasErr o "unneededOption: `set_option maxHeartbeats` is not needed here"
  hasErr o "fasterTactic: simpa using congrArg List.length h → simpa only [List.append_nil] using"
  hasErr o "fasterTactic: erw [Nat.add_zero, h] → rw [Nat.add_zero, h]"
  hasErr o "fasterTactic: grind →"
  let t ← IO.FS.readFile path
  check (!(has t "set_option") && has t "simpa only [List.append_nil] using congrArg List.length h" &&
    !has t "erw" && !has t "by grind\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Replay a speed proposal for a tactic outside the fixed list and log the accepted replacement. -/
def proposedSpeedup : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Speed.lean"
  let log := r / "speed.jsonl"
  let stmt := "theorem speed (a : Nat) : a = a := by "
  IO.FS.writeFile path (stmt ++ "omega\n")
  let script := r / "speed.sh"
  IO.FS.writeFile script ("#!/bin/sh\npython3 -c 'import json,sys; r=json.load(sys.stdin); " ++
    "print(json.dumps({\"candidates\": [\"skip\", \"rfl\"] if r.get(\"kind\") == \"speed\" " ++
    "and r[\"steps\"] == [\"omega\"] and \"⊢\" in r[\"goal\"] else []}))'\n")
  ok (← sh "chmod" #["+x", script.toString] r)
  let o ← run #["--stage", "optimize", "--rules", "fasterTactic", "--min-saving", "0",
    "--check", "--apply", path.toString] r (env := #[("LEANPERF_PAIR_MODEL", some script.toString),
      ("LEANPERF_PAIR_LOG", some log.toString)])
  ok o
  hasErr o "fasterTactic: omega → rfl"
  check ((← IO.FS.readFile path) == stmt ++ "rfl\n") o.err
  let row ← IO.ofExcept (Json.parse (← IO.FS.readFile log))
  let base ← IO.ofExcept (row.getObjValAs? Nat "before")
  let cost ← IO.ofExcept (row.getObjValAs? Nat "after")
  check (get row ["kind"] == "speed" && get row ["steps"] == toJson #["omega"] &&
    get row ["merged"] == "rfl" && cost < base) s!"{row}"

def unneededSeals : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Seals.lean"
  let needed := "seal g in\ntheorem needsSeal : g 1 = g 1 := by\n  fail_if_success have : g 1 = 1 := rfl\n  rfl\n"
  IO.FS.writeFile path ("def g (n : Nat) : Nat := n\n\n-- Keeps definitional checks from unfolding `g`.\n" ++
    "seal g in\ntheorem unrelated (n : Nat) : n = n := rfl\n\n" ++ needed)
  let o ← run #["--tactics", "--rules", "unneededSeal", "--check", "--apply", path.toString] r
  ok o; hasErr o "unneededSeal: `seal` is not needed here"; hasErr o "1 edits"
  let t ← IO.FS.readFile path
  check (has t "def g (n : Nat) : Nat := n\n\ntheorem unrelated" && has t needed) t
  ok (← sh "lake" #["env", "lean", path.toString] r)

def tacticCache : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Leaf.lean"
  let base := r / "Fixture" / "Base.lean"
  let marker := r / "replays"
  let source := "import Lean\nimport Fixture.Base\n" ++
    "run_cmd IO.FS.withFile \"replays\" .append fun h => h.putStrLn \"ran\"\n" ++
    "theorem leaf (xs ys : List Nat) (h : xs = ys) : (xs ++ []).length = ys.length := by simpa using congrArg List.length h\n"
  IO.FS.writeFile path source
  let scan (saving : Nat) := run #["--tactics", "--min-saving", toString saving,
    path.toString, base.toString, path.toString] r
  let first ← scan 0
  ok first; hasErr first "1 built"; hasErr first "fasterTactic"
  let cached ← scan 0
  ok cached; hasErr cached "1 reused, 0 built"
  check (first.out == cached.out && (← IO.FS.readFile marker) == "ran\n") cached.out
  let high ← scan 100000
  ok high; check (high.out == "") high.out
  IO.FS.writeFile base ((← IO.FS.readFile base) ++ "\n-- dependency changed\n")
  ok (← scan 0)
  check ((← IO.FS.readFile marker) == "ran\nran\nran\n") "threshold or dependency cache key"
  IO.FS.writeFile path (source ++ "example : False := True.intro\n")
  for _ in [:2] do
    let broken ← scan 0
    check (broken.code != 0) "broken tactic input succeeded"
    hasErr broken "1 failed files"
  check ((← IO.FS.readFile marker) == "ran\nran\nran\nran\nran\n") "cached an incomplete analysis"

def arithmeticPremises : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Arithmetic.lean"
  -- Stand-ins let this core-only fixture exercise premise discovery and replay. The unused
  -- local must disappear and the longer explicit proof must not hide a shorter alternative.
  IO.FS.writeFile path ("macro \"nlinarith\" : tactic => `(tactic| first | rfl | rfl | rfl | exact Or.inl (by assumption))\n" ++
    "macro \"linarith\" : tactic => `(tactic| first | rfl | exact Or.inl (by assumption))\n" ++
    "macro \"linarith\" \" only \" \"[\" h:ident \"]\" : tactic => `(tactic| exact Or.inl $h)\n" ++
    "theorem choose (P Q : Prop) (unused : Q) (needed : P) : P ∨ False := by nlinarith\n")
  let args := #["--tactics", "--min-saving", "0", "--check", path.toString]
  let fastest ← run args r
  ok fastest; hasOut fastest ": P ∨ False := by linarith only [needed]\n"
  let shorter ← run (args.push "--shorter") r
  ok shorter; hasOut shorter ": P ∨ False := by linarith\n"

def parallelReplays : IO Unit := withFixture fun r => do
  let write (name peer : String) := do
    let path := r / "Fixture" / (name ++ ".lean")
    IO.FS.writeFile path ("import Lean\nrun_cmd do\n" ++
      s!"  IO.FS.writeFile {name.quote} \"\"\n" ++
      s!"  for _ in [:250] do\n    if ← System.FilePath.pathExists {peer.quote} then break\n    IO.sleep 20\n" ++
      s!"  unless ← System.FilePath.pathExists {peer.quote} do throwError \"missing concurrent replay\"\n" ++
      "set_option maxHeartbeats 500000 in\nexample : True := True.intro\n")
    return path
  let a ← write "First" "Second"
  let b ← write "Second" "First"
  let c := r / "Fixture" / "Third.lean"
  IO.FS.writeFile c "set_option maxHeartbeats 600000 in\nexample : True := True.intro\n"
  let args := #["--tactics", "--check", c.toString, b.toString, a.toString]
  let cold ← run (args ++ #["--jobs", "2"]) r
  ok cold; hasErr cold "3 edits"
  let warm ← run (args ++ #["--jobs", "1"]) r
  ok warm; check (cold.out == warm.out) warm.out
  -- An unsaved buffer can differ from the saved snapshot being analyzed by a worker.
  let req := Json.mkObj [("path", toJson a.toString), ("text", toJson "example : False := True.intro\n")]
  let buffer ← run #["--project", "--serve", "--batch-replay", "--tactics", "--jobs=2",
    a.toString, b.toString] r (some (req.compress ++ "\n"))
  ok buffer
  let reply ← IO.ofExcept (Json.parse buffer.out)
  check ((reply.getObjValAs? Nat "elabErrors").toOption.any (· > 0)) buffer.out

def explicitArithmeticPremises : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Explicit.lean"
  let commented := "example : Picked (3, 4) := by nlinarith [picked /- keep -/ (3, 4)]\n"
  IO.FS.writeFile path ("axiom Picked : Nat × Nat → Prop\naxiom picked (p : Nat × Nat) : Picked p\n" ++
    "syntax \"nlinarith\" \"[\" term,* \"]\" : tactic\n" ++
    "macro_rules | `(tactic| nlinarith [$h:term]) => `(tactic| first | rfl | rfl | rfl | exact $h)\n" ++
    "syntax \"linarith\" \"only\" \"[\" term,* \"]\" : tactic\n" ++
    "macro_rules | `(tactic| linarith only [$h:term]) => `(tactic| exact $h)\n" ++
    "example : Picked (1, 2) := by nlinarith [picked (1, 2)]\n" ++ commented)
  let o ← run #["--tactics", "--min-saving", "0", "--check", "--apply", path.toString] r
  ok o
  let rewritten ← IO.FS.readFile path
  check (has rewritten "by linarith only [picked (1, 2)]\n" && has rewritten commented) rewritten

def proofCompression : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Compress.lean"
  let untouched := "example (P : Prop) (h : P) : P := by /- retain this explanation -/ exact h\n"
  IO.FS.writeFile path ("axiom Tag : Nat → Prop\naxiom tagWitness (n : Nat) : Tag (n + 1)\n" ++
    "theorem previous (x : Nat) : Tag (x + 1) := tagWitness x\n" ++
    "example (y : Nat) : Tag (y + 1) := by\n  have intermediate := tagWitness y\n  exact intermediate\n" ++
    "example (P Q : Prop) (h : P ↔ Q) : Q ↔ P := by\n  constructor\n  · exact h.mpr\n  · exact h.mp\n" ++
    "example (P Q : Prop) (h : P) (k : Q) : P ∧ Q := by\n  constructor\n  · exact h\n  · exact k\n" ++ untouched)
  let o ← run #["--compress", "--apply", path.toString] r
  ok o; hasErr o "reuseProof"
  let t ← IO.FS.readFile path
  check (has t ": Tag (y + 1) := previous y" || has t ": Tag (y + 1) := tagWitness y") t
  check (has t ": Q ↔ P := Iff.symm h" || has t ": Q ↔ P := h.symm") t
  check (has t ": P ∧ Q := ⟨h, k⟩" && has t untouched) t
  ok (← sh "lake" #["env", "lean", path.toString] r)

def overlappingSavings : IO Unit := do
  let change (a b : Nat) (s : String) : Cli.Finding := {
    rule := "test", edit := some { range := ⟨⟨0, a⟩, ⟨0, b⟩⟩, newText := s } }
  let src := "αβγδεζηθ"
  let outer := change 0 8 "some long text"
  let inner := #[change 0 4 "a", change 4 8 "b"]
  check (Cli.rewrite src (inner.push outer) true == ("ab", 2)) "missed disjoint savings"
  check (Cli.rewrite src (inner.push (change 0 8 "x")) true == ("x", 1)) "missed outer savings"

def signatureCompression : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Signatures.lean"
  let comment := "theorem annotated (x : Nat) : @Eq.{1} /- preserve -/ Nat x x := rfl\n"
  IO.FS.writeFile path ("import Lean\nuniverse u\n" ++
    "theorem identityAt : ∀ {A : Type u} [choice : Inhabited A] (item : A), @Eq.{u + 1} A item item := by intros; rfl\n" ++
    "example : 1 = 1 := identityAt (A := Nat) (choice := inferInstance) (item := 1)\n" ++
    "theorem pinned : Nonempty.{2} PUnit.{2} := ⟨PUnit.unit⟩\n" ++
    "run_cmd do\n  let d ← Lean.getConstInfo `pinned\n" ++
    "  unless d.levelParams.isEmpty do throwError \"pinned acquired a universe parameter\"\n" ++ comment)
  let o ← run #["--compress", "--cosmetic", "--apply", path.toString] r
  ok o; hasErr o "shorterSignature"
  let text ← IO.FS.readFile path
  check (has text comment && !has text "@Eq.{u + 1}") text
  ok (← sh "lake" #["env", "lean", path.toString] r)

def relationChains : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Relations.lean"
  IO.FS.writeFile path ("theorem chain (A B C D : Prop) (step : (A ↔ B) ∧ (C ↔ B)) (tail : C ↔ D) : A ↔ D := by\n" ++
    "  constructor\n  · intro a; exact tail.mp (step.2.mpr (step.1.mp a))\n" ++
    "  · intro d; exact step.1.mpr (step.2.mp (tail.mpr d))\n" ++
    "theorem takeRight (P Q : Prop) (h : P ∧ Q) : Q := by\n  obtain ⟨_, q⟩ := h\n  exact q\n")
  -- `simp_all` closes the first theorem in fewer bytes; this test is about the relation chain.
  let o ← run #["--compress", "--cosmetic", "-A", "shorterBlock", "--apply", path.toString] r
  ok o
  let t ← IO.FS.readFile path
  check (has t ": A ↔ D := (step.1.trans step.2.symm).trans tail" && has t ": Q := h.2") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

def pruneHaves : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Prune.lean"
  IO.FS.writeFile path ("axiom Secret : Prop\naxiom secret : Secret\naxiom Goal : Prop\naxiom solve : Secret → Goal\n" ++
    "theorem pruned : Goal := by\n  have needed : Secret := secret\n" ++
    "  have unnecessary : True := by\n    exact True.intro\n" ++
    "  have annotated : True := by /- keep this explanation -/ trivial\n" ++
    "  apply solve\n  first | assumption | sorry\n")
  -- `unneededStep` deletes the same line, and `termCompile` with `shorterBlock` take out more steps
  -- than the deletion; this test is about `unusedHave`.
  let o ← run #["--compress", "-A", "unneededStep,termCompile,shorterBlock", "--apply", path.toString] r
  ok o; hasErr o "unusedHave"
  let text ← IO.FS.readFile path
  check (!has text "unnecessary" && has text "have needed" && has text "have annotated") text
  ok (← sh "lake" #["env", "lean", path.toString] r)

def alternativeProof : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Route.lean"
  let protectedProof := "theorem protectedRoute (make : True → Ticket) : Result := by\n" ++
    "  have localTicket := make True.intro\n  exact @issue localTicket\n"
  let annotated := "theorem annotated (a : A) : C := by\n  /- explain the route -/\n  exact finish (via a)\n"
  let source := "axiom A : Prop\naxiom B : Prop\naxiom C : Prop\n" ++
    "axiom via : A → B\naxiom finish : B → C\n" ++
    "theorem route (a : A) (b : B) : C := by\n  have intermediate := via a\n  exact finish intermediate\n" ++
    "class Ticket : Prop where\n  valid : True\naxiom grant : Ticket\nattribute [instance] grant\n" ++
    "axiom Result : Prop\naxiom issue [Ticket] : Result\n" ++ protectedProof ++ annotated
  IO.FS.writeFile path source
  let flags := #["--compress", "--rules", "reprove", path.toString]
  let preview ← run flags r
  ok preview; hasOut preview "+theorem route (a : A) (b : B) : C := finish b"
  check ((← IO.FS.readFile path) == source) "preview modified source"
  let applied ← run (flags.push "--apply") r
  ok applied; hasErr applied "reprove:"
  let rewritten ← IO.FS.readFile path
  check (has rewritten " : C := finish b" && has rewritten protectedProof && has rewritten annotated) rewritten
  let again ← run flags r
  ok again; check again.out.isEmpty again.out
  ok (← sh "lake" #["env", "lean", path.toString] r)

def redundantSteps : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Steps.lean"
  let source := "import Lean\naxiom P : Nat → Prop\naxiom p : ∀ n, P n\ndef Q (n : Nat) : Prop := P n\n" ++
    "axiom ex : ∀ n : Nat, ∃ m, m = n\n" ++
    "theorem typed (n : Nat) : P n ∧ P (n + 1) := by\n" ++
    "  have h : P n := p n\n" ++
    "  have h' : Q (n + 1) := p (n + 1)\n" ++
    "  have : P (n + 2) := p (n + 2)\n" ++
    "  have hb : P (n + 3) := by exact p _\n" ++
    "  obtain ⟨m, hm⟩ : ∃ m,\n      m = n := ex n\n" ++
    "  obtain ⟨k, hk⟩ : ∃ k, k = n := ⟨n, rfl⟩\n" ++
    "  show P n ∧ P (n + 1)\n  exact ⟨h, h'⟩\n" ++
    "theorem reshaped (n : Nat) : Q n := by\n  show P n\n  exact p n\n" ++
    "theorem plain (n : Nat) : n = n := by\n  classical\n  rfl\n" ++
    "theorem needed (q : Prop) : True := by\n  classical\n" ++
    "  have : (if q then 1 else 0) ≤ 1 := by split <;> decide\n  trivial\n" ++
    -- The inferred type reaches the same instance by another path. Only elaborating the whole
    -- theorem shows whether the rest of the proof notices.
    "class Le (α : Type) where le : α → α → Prop\ninstance leNat : Le Nat := ⟨Nat.le⟩\n" ++
    "class Order (α : Type) extends Le α\ninstance : Order Nat := { le := Nat.le }\n" ++
    "axiom refl' {α : Type} [Order α] (a : α) : Le.le a a\n" ++
    "open Lean Elab Meta Tactic in\nelab \"exact_syntactic \" h:ident : tactic => withMainContext do\n" ++
    "  let e ← elabTerm h none\n" ++
    "  unless (← instantiateMVars (← inferType e)) == (← getMainTarget).consumeMData do\n" ++
    "    throwError \"the types differ\"\n  closeMainGoal `exact_syntactic e\n" ++
    "theorem viaOrder : @Le.le Nat leNat 1 1 := by\n  have v : @Le.le Nat leNat 1 1 := refl' 1\n  exact v\n" ++
    "theorem strictOrder : @Le.le Nat leNat 1 1 := by\n  have s : @Le.le Nat leNat 1 1 := refl' 1\n  exact_syntactic s\n"
  IO.FS.writeFile path source
  let o ← run #["--compress", "--rules", "restatedType,redundantShow,unneededClassical", "--apply", path.toString] r
  ok o; hasErr o "6 edits"
  let t ← IO.FS.readFile path
  for kept in ["have h' : Q (n + 1) := p (n + 1)", "have hb : P (n + 3) := by exact p _",
      "obtain ⟨k, hk⟩ : ∃ k, k = n := ⟨n, rfl⟩", "  show P n\n", "  classical\n  have",
      "have s : @Le.le Nat leNat 1 1 := refl' 1"] do
    check (has t kept) s!"removed {kept.quote}\n{t}"
  for dropped in ["have h := p n\n", "have := p (n + 2)\n", "obtain ⟨m, hm⟩ := ex n\n",
      "⟨n, rfl⟩\n  exact ⟨h, h'⟩", "n = n := by\n  rfl", "have v := refl' 1\n"] do
    check (has t dropped) s!"missing {dropped.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

def simpErasures : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Erase.lean"
  let keep := "theorem keep (n : Nat) (h : n + 0 = two) : n = two := by\n  simp [-two_eq] at h\n  exact h\n"
  IO.FS.writeFile path ("def two : Nat := 2\n@[simp] theorem two_eq : two = 2 := rfl\n" ++ keep ++
    "theorem drop (n : Nat) (h : n + 0 = 3) : n = 3 := by\n  simp [-two_eq] at h\n  exact h\n" ++
    "theorem part (n : Nat) (h : n + 0 = two) : n = two := by\n  simp [-two_eq, -Nat.mul_one] at h\n  exact h\n")
  let o ← run #["--compress", "--rules", "unneededErasure", "--apply", path.toString] r
  ok o; hasErr o "2 edits"
  let t ← IO.FS.readFile path
  check (has t keep && has t "n = 3 := by\n  simp at h\n" && has t "simp [-two_eq] at h\n  exact h\n" &&
    !has t "Nat.mul_one") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

def repeatedGoals : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Repeated.lean"
  let single := "theorem different (a : Nat) : a < a + 2 :=\n" ++
    "  have h : a < a + 2 := by omega\n  h\n"
  let repeated := fun (name arg : String) =>
    s!"theorem {name} ({arg} : Nat) : {arg} < {arg} + 1 :=\n" ++
      s!"  have h : {arg} < {arg} + 1 := by omega\n  h\n"
  let contents := repeated "one" "a" ++ repeated "two" "b" ++ repeated "three" "c" ++ single
  let flags := #["--compress", "--rules", "repeatedGoal", path.toString]
  IO.FS.writeFile path contents
  let o ← run flags r
  ok o
  hasErr o "repeatedGoal: 3 sites prove ∀ (a : Nat), a < a + 1"
  hasErr o "heartbeats to save (lines 2, 5, 8)"
  check (count o.err "repeatedGoal:" == 1) o.err
  check o.out.isEmpty o.out
  let applied ← run (flags.push "--apply") r
  ok applied
  hasErr applied "0 edits"
  check ((← IO.FS.readFile path) == contents) "repeatedGoal changed the source"
  IO.FS.writeFile path (single ++ "theorem first : True := by trivial\ntheorem second : True := by trivial\n" ++
    "theorem outer (a : Nat) : a < a + 2 ∧ True := by\n  constructor\n  · omega\n  · trivial\n")
  let none ← run flags r
  ok none
  checkNot (has none.err "repeatedGoal:") none.err
  -- The enclosing proofs cannot be counted because their statements mention a generated name.
  IO.FS.writeFile path ("axiom aux._generated : Prop\naxiom auxProof : aux._generated\n" ++
    "theorem first (a : Nat) : a < a + 1 ∧ aux._generated := by\n  constructor\n  · omega\n  · exact auxProof\n" ++
    "theorem second (b : Nat) : b < b + 1 ∧ aux._generated := by\n  constructor\n  · omega\n  · exact auxProof\n")
  let bullets ← run flags r
  ok bullets
  hasErr bullets "repeatedGoal: 2 sites prove ∀ (a : Nat), a < a + 1"
  hasErr bullets "heartbeats to save (lines 5, 9)"
  check (count bullets.err "repeatedGoal:" == 1) bullets.err

def shorterBlocks : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Blocks.lean"
  let commented := "theorem commented (a b : Nat) (h : a = b) : a + 0 = b := by\n  rw [Nat.add_zero]\n" ++
    "  -- now it is the hypothesis\n  exact h\n"
  let data := "def d : Nat := by\n  apply Nat.succ\n  exact Nat.zero\n"
  IO.FS.writeFile path ("axiom Hard : Prop\naxiom hard : Hard\n@[irreducible] def f (n : Nat) : Nat := n + 1\n" ++
    "theorem whole (a b : Nat) (h : a = b) : a + 0 = b := by\n  rw [Nat.add_zero]\n  exact h\n" ++
    "theorem bullets (n : Nat) : n + 0 = n ∧ 0 + n = n := by\n  constructor\n" ++
    "  · rw [Nat.add_zero]\n  · rw [Nat.zero_add]\n" ++
    "theorem tail (a b : Nat) (h : a ≤ b) : Hard ∧ a ≤ b + 1 := by\n  refine ⟨hard, ?_⟩\n" ++
    "  apply Nat.le_trans h\n  apply Nat.le_succ\n" ++
    "theorem nested (n : Nat) : Hard ∧ f n ≠ 0 := by\n  refine ⟨hard, ?_⟩\n" ++
    "  have key : f n = n + 1 := by\n    rw [f]\n  rw [key]\n  exact Nat.succ_ne_zero n\n" ++
    "structure Both (p q : Prop) : Prop where\n  l : p\n  r : q\n" ++
    "theorem fanned (a b : Nat) (h : a = b) : Both (a + 0 = b) (b = a + 0) := by\n" ++
    "  constructor\n  · rw [Nat.add_zero]\n    exact h\n  · rw [Nat.add_zero]\n    exact h.symm\n" ++
    commented ++ data ++ "theorem short : 1 = 1 := by rfl\n")
  -- Strict about speed: these commands take a few heartbeats each.
  let o ← run #["--compress", "--rules", "shorterBlock", "--apply", path.toString] r
    (env := #[("LEANPERF_PAIR_MODEL", some ""), ("LEANPERF_TOLERANCE", some "0")])
  ok o
  let t ← IO.FS.readFile path
  -- `omega` would be slower than the two `apply` steps of `tail`, which stay.
  for s in ["a + 0 = b := by omega\n", "0 + n = n := by simp\n",
      "refine ⟨hard, ?_⟩\n  apply Nat.le_trans h\n  apply Nat.le_succ\n",

      commented, data, "theorem short : 1 = 1 := by rfl\n"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  -- `omega` is slower than `rw [key]` and `exact Nat.succ_ne_zero n` too.
  check (has t "  rw [key]\n  exact Nat.succ_ne_zero n\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)
  -- A step whose goals its bullets close one each becomes `step <;> closer`: with the default
  -- tolerance, since in a command this small the closer costs a heartbeat more.
  let fan := r / "Fixture" / "Fanned.lean"
  IO.FS.writeFile fan ("structure Both (p q : Prop) : Prop where\n  l : p\n  r : q\n" ++
    "theorem fanned (a b : Nat) (h : a = b) : Both (a + 0 = b) (b = a + 0) := by\n" ++
    "  constructor\n  · rw [Nat.add_zero]\n    exact h\n  · rw [Nat.add_zero]\n    exact h.symm\n")
  ok (← run #["--compress", "--rules", "shorterBlock", "--apply", fan.toString] r)
  check (has (← IO.FS.readFile fan) "(b = a + 0) := by constructor <;> ") (← IO.FS.readFile fan)
  ok (← sh "lake" #["env", "lean", fan.toString] r)

def shorterSimp : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "ShorterSimp.lean"
  let needed := "  simp only [f_eq, g_eq] at h\n"
  let commented := "  simp only [Nat.add_zero, /- keep this -/ Nat.zero_add] at h\n"
  let fanned := "  constructor <;> simp [f_eq, g_eq]\n"
  let tiny := "theorem tiny (n : Nat) : n + 0 = n := by simp []\n"
  IO.FS.writeFile path ("set_option linter.unusedSimpArgs false\n" ++
    "axiom P : Nat → Nat → Prop\naxiom marked : Nat → Nat\n" ++
    "@[simp] axiom marked_eq (n : Nat) : marked n = n\n" ++
    "axiom f : Nat → Nat\naxiom g : Nat → Nat\n" ++
    "axiom f_eq (n : Nat) : f n = n\naxiom g_eq (n : Nat) : g n = n\n" ++
    "axiom nested (xs : List Nat) : g xs.length = xs.length\n" ++
    "def wrap (n : Nat) := n\ndef unused (n : Nat) := n\n" ++
    "theorem partialList (n : Nat) (h : P (n + 0) (marked n)) : P n (marked n) := by\n" ++
    "  simp only [Nat.add_zero, Nat.zero_add] at h\n  exact h\n" ++
    "theorem wholeList (n : Nat) : n + 0 = n := by\n  simp only [Nat.add_zero]\n" ++
    "theorem keepBoth (n : Nat) (h : P (f n) (g n)) : P n n := by\n" ++ needed ++ "  exact h\n" ++
    "theorem keepComment (n : Nat) (h : P (n + 0) (marked n)) : P n (marked n) := by\n" ++ commented ++ "  exact h\n" ++
    "theorem dropOnly (n : Nat) (h : P (f n) n) : P n n := by\n" ++
    "  simp only [f_eq, ← (nested [1, 2]), Nat.zero_add] at h\n  exact h\n" ++
    "theorem erasure (n : Nat) (h : P (n + 0) (marked n)) : P n (marked n) := by\n" ++
    "  simp [Nat.add_zero, -marked_eq] at h\n  exact h\n" ++
    "theorem allList (n : Nat) : n + 0 = n := by\n  simp_all only [Nat.add_zero]\n" ++
    "theorem usingList (n : Nat) (h : P n n) : P (n + 0) n := by\n  simpa only [Nat.add_zero] using h\n" ++
    "theorem dsimpList (n : Nat) (h : P (wrap n) n) : P n n := by\n" ++
    "  dsimp only [wrap, unused] at h\n  exact h\n" ++
    "theorem twoGoals (n : Nat) : f n = n ∧ g n = n := by\n" ++ fanned ++ tiny)
  let o ← run #["--compress", "--rules", "shorterSimp", "--apply", path.toString] r
  ok o; hasErr o "7 edits"
  let t ← IO.FS.readFile path
  for s in [needed, commented, fanned, tiny, "  simp only [Nat.add_zero] at h\n", "  simp\n",
      "  simp [f_eq] at h\n", "  simp [-marked_eq] at h\n", "  simp_all\n",
      "  simpa using h\n", "  dsimp [wrap] at h\n"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

def redundantAscriptions : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Ascriptions.lean"
  let cast := "theorem casted (m : Nat) : ((m : Int) + 1 : Int) = (m : Int) + 1 := by\n  exact rfl\n"
  let needed := "theorem needed : (0 : Int) - 1 < 0 := by\n  have h : (0 : Int) - 1 < 0 := by decide\n  exact h\n"
  IO.FS.writeFile path ("axiom P : Nat → Prop\naxiom p : ∀ n, P n\n" ++
    "theorem pair (n : Nat) : P n ∧ P (n + 1) := by\n  exact ⟨(p n : P n), (p (n + 1) : P (n + 1))⟩\n" ++
    "theorem binders : ∀ n, P n := by\n  exact fun (n : Nat) => p n\n" ++
    "theorem typed : ∀ n, P n := by\n  exact fun n : Nat => p n\n" ++
    "theorem applied (n : Nat) : P (n + 1) := by\n  exact (p (n + 1) : P (n + 1))\n" ++ cast ++ needed ++
    "theorem inferred (n : Nat) : n + 0 = n := by\n  have h := (Nat.add_zero n : n + 0 = n)\n  exact h\n")
  let o ← run #["--compress", "--rules", "redundantAscription", "--apply", path.toString] r
  ok o
  let t ← IO.FS.readFile path
  for s in ["exact ⟨p n, p (n + 1)⟩\n", "binders : ∀ n, P n := by\n  exact fun n => p n\n", "exact fun n => p n\ntheorem applied",
      "exact p (n + 1)\n", cast, needed, "have h := Nat.add_zero n\n"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

def joinedLines : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Layout.lean"
  let multi := "theorem multi (a : Nat) : a = a := by\n  have h : a = a := rfl\n  exact h\n"
  let long := "theorem long (aaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbbbb cccccccccccccccccccccccc : Nat) :\n" ++
    "    aaaaaaaaaaaaaaaaaaaa + bbbbbbbbbbbbbbbbbbbbbbbbbbbb ≥ bbbbbbbbbbbbbbbbbbbbbbbbbbbb + 0 := by\n  omega\n"
  let commented := "theorem commented (a : Nat) : a = a := by\n  -- reflexivity\n  rfl\n"
  let bullets := "theorem bullets : True ∧ True := by\n  constructor\n  · trivial\n  · trivial\n"
  IO.FS.writeFile path ("theorem sig (a : Nat)\n    (b : Nat) : a + b = b + a := by\n  omega\n" ++ multi ++
    "theorem term (a b : Nat) (h : a = b) : b = a := by\n  exact\n    h.symm\n" ++ long ++ commented ++
    bullets ++ "def f (n : Nat) : Nat :=\n  n +\n    1\n" ++
    "theorem opens (a b : Nat) (h : a = b) : b = a := by\n  exact\n    Eq.symm\n      h\n")
  let o ← run #["--layout", "--apply", path.toString] r
  ok o
  let t ← IO.FS.readFile path
  for s in ["theorem sig (a : Nat) (b : Nat) : a + b = b + a := by omega\n", multi,
      "theorem term (a b : Nat) (h : a = b) : b = a := by exact h.symm\n", long, commented, bullets,
      "def f (n : Nat) : Nat := n + 1\n", "(h : a = b) : b = a := by exact Eq.symm h\n"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Comments inside declarations go only when asked for; docstrings, string literals and the
    comments between declarations stay. A bullet takes the step its comment had pushed down. -/
def strippedComments : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Comments.lean"
  let doc := "/-- The docstring stays. -/\ntheorem doc (a : Nat) : a = a := by\n"
  let between := "-- between declarations\n"
  -- Declarations are only parsed, so `variable` naming one fails to elaborate; that must not matter.
  IO.FS.writeFile path ("def CommentCarrier := Nat\nvariable (c : CommentCarrier)\n" ++
    doc ++ "  -- reflexivity\n  rfl -- done\n" ++ between ++
    "theorem bullets : True ∧ True := by\n  constructor\n  · -- the first\n    trivial\n  · trivial\n" ++
    "def s : String := \"-- not a comment\" /- inline -/\n")
  let o ← run #["--layout", "--apply", path.toString] r
  ok o
  check (has (← IO.FS.readFile path) "-- reflexivity") "comments go without --rules"
  let o ← run #["--layout", "--rules", "stripComments", "--apply", path.toString] r
  ok o; hasErr o "stripComments:"
  let t ← IO.FS.readFile path
  for s in [doc ++ "  rfl\n" ++ between, "  · trivial\n  · trivial\n", "def s : String := \"-- not a comment\"\n"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- A local proof named once is inlined; one named twice stays, and so does one that no inlined
    form of elaborates. `by exact e` becomes `e`, `intro` with `exact` a `fun`, and `.mp` `.1`. -/
def golfRules : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Golf.lean"
  let twice := "theorem twice (a b : Nat) (h : a = b) : b = a ∧ b = a := by\n  have h' : b = a := h.symm\n  exact ⟨h', h'⟩\n"
  IO.FS.writeFile path ("theorem once (a b : Nat) (h : a = b) : b = a := by\n  have h' : b = a := h.symm\n" ++
    "  exact h'\n" ++ twice ++
    "theorem typed (a : Nat) : a + 0 = a := by\n  have h : a + 0 = a := rfl\n  rw [h]\n" ++
    "theorem term (p q : Prop) (hp : p) (h : p → q) : q := by exact h hp\n" ++
    "theorem proj (p q : Prop) (hp : p) (h : p ↔ q) : q := h.mp hp\n" ++
    "theorem intros (p : Prop) : p → p := by\n  intro x\n  exact x\n")
  let o ← run #["--compress", "--rules", "inlineHave,termExact,shortProjection", "--apply", path.toString] r
  ok o; hasErr o "inlineHave:"; hasErr o "termExact:"
  let t ← IO.FS.readFile path
  -- `rw [rfl]` and `rw [(rfl : a + 0 = a)]` both fail: `rfl` proves `a = a`, which rewrites nothing.
  for s in ["b = a := by\n  exact h.symm\n", twice, "have h : a + 0 = a := rfl\n  rw [h]\n", "q := h hp\n",
      "q := h.1 hp\n", "p → p := fun x ↦ x\n"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Flat destructuring is replaced by projections when the shorter proof elaborates. -/
def golfObtainProjection : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "ObtainProjection.lean"
  let pair := "theorem pair (A B : Prop) (h : A ∧ B) : B ∧ A := by\n"
  let iff := "theorem directions (A B : Prop) (h : A ↔ B) : B ↔ A := by\n"
  let triple := "theorem triple (A B C : Prop) (h : A ∧ B ∧ C) : C ∧ B ∧ A := by\n"
  let wildcard := "theorem wildcard (n m : Nat) (h : n = m ∧ True) : m = n := by\n"
  let keep :=
    "theorem witness (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n := by\n" ++
    "  obtain ⟨n, hn⟩ := h\n  exact ⟨n, hn⟩\n" ++
    "theorem unused (A B : Prop) (h : A ∧ B) : A := by\n" ++
    "  obtain ⟨a, b⟩ := h\n  exact a\n" ++
    "theorem commented (A B : Prop) (h : A ∧ B) : B ∧ A := by\n" ++
    "  obtain ⟨a, b⟩ := h -- keep this\n  exact And.intro b a\n" ++
    "theorem rebound (A B : Prop) (h : A ∧ B) : B ∧ A := by\n" ++
    "  obtain ⟨a, b⟩ := h\n  have h : A ∧ B := ⟨a, b⟩\n  exact And.intro b a\n"
  IO.FS.writeFile path (pair ++ "  obtain ⟨a, b⟩ := h\n  exact And.intro b a\n" ++
    iff ++ "  rcases h with ⟨a, b⟩\n  exact Iff.intro b a\n" ++
    triple ++ "  obtain ⟨a, b, c⟩ := h\n  constructor\n  · exact c\n  · exact And.intro b a\n" ++
    wildcard ++ "  obtain ⟨a, _⟩ := h\n  exact a.symm\n" ++ keep)
  let o ← run #["--compress", "--rules", "obtainProjection", "--apply", path.toString] r
  ok o; hasErr o "obtainProjection:"
  let t ← IO.FS.readFile path
  let expected := pair ++ "  exact And.intro h.2 h.1\n" ++
    iff ++ "  exact Iff.intro h.2 h.1\n" ++
    triple ++ "  constructor\n  · exact h.2.2\n  · exact And.intro h.2.1 h.1\n" ++
    wildcard ++ "  exact h.1.symm\n" ++ keep
  check (t == expected) s!"unexpected projection rewrites\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Structural steps become terms with tactic leaves, preserving comments and unsupported blocks. -/
def golfTermCompile : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "TermCompile.lean"
  let unbulleted := "theorem unbulleted (p q : Prop) (a : p) (b : q) : p ∧ q := by\n" ++
    "  constructor\n  exact a\n  exact b\n"
  let commented := "theorem commented (p : Prop) (h : p) : p ∧ p := by\n" ++
    "  constructor\n  · exact h\n  /- keep this -/\n  · exact h\n"
  let wide := "theorem wide (p : Prop) (firstProofOfTheProposition : p) (secondProofOfTheClaim : p) : p ∧ p := "
  let longName := "proof" ++ String.ofList (List.replicate 46 'X')
  let overwide := s!"theorem overwide (p : Prop) ({longName} : p) : p ∧ p := by\n" ++
    s!"  refine ⟨\n    ?_, ?_⟩\n  · exact {longName}\n  · exact {longName}\n"
  IO.FS.writeFile path (
    "theorem pair (p q : Prop) (a : p) (b : q) : p ∧ q := by\n  constructor\n  · exact a\n  · exact b\n" ++
    "theorem abstract (p : Prop) : p → p ∧ p := by\n  intro x\n  constructor\n  · exact x\n  · exact x\n" ++
    "theorem refined (p : Prop) (h : p) : p ∧ p := by\n  refine ⟨?_, h⟩\n  · exact h\n" ++
    "theorem refinedRest (n : Nat) : 0 + n = n ∧ True := by\n  refine ⟨?_, True.intro⟩\n  simp\n" ++
    "theorem refinedApp (n : Nat) : 0 + n = n ∧ True := by\n  refine And.intro ?_ ?_\n  · simp\n  · exact True.intro\n" ++
    "theorem withSimp (n : Nat) : 0 + n = n ∧ True := by\n  constructor\n  · simp\n  · exact True.intro\n" ++
    wide ++ "by\n  constructor\n  · exact firstProofOfTheProposition\n  · exact secondProofOfTheClaim\n" ++
    unbulleted ++ commented ++ overwide)
  let o ← run #["--compress", "--rules", "termCompile", "--apply", path.toString] r
  ok o; hasErr o "termCompile:"
  let t ← IO.FS.readFile path
  for s in ["p ∧ q := ⟨a, b⟩\n", "p → p ∧ p := fun x ↦ ⟨x, x⟩\n", "p ∧ p := ⟨h, h⟩\n",
      "refinedRest (n : Nat) : 0 + n = n ∧ True := ⟨by simp, True.intro⟩\n",
      "refinedApp (n : Nat) : 0 + n = n ∧ True := And.intro (by simp) True.intro\n",
      "withSimp (n : Nat) : 0 + n = n ∧ True := ⟨by simp, True.intro⟩\n",
      wide ++ "\n  ⟨firstProofOfTheProposition, secondProofOfTheClaim⟩\n", unbulleted, commented, overwide] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Adjacent tactics combine when their locations match and the replacement preserves the layout
    and comments. -/
def golfTacticPairs : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "GolfPairs.lean"
  let different := "  simp only [Nat.zero_add] at h\n  exact h'\n"
  let commented := "  rw [Nat.add_zero]\n  /- keep this -/\n  rw [Nat.zero_add]\n"
  let sameLine := "  rw [Nat.add_zero]; rw [Nat.zero_add]\n"
  let indent := String.ofList (List.replicate 68 ' ')
  let wide := s!"{indent}rw [Nat.add_zero, Nat.zero_add]\n{indent}rw [h]\n"
  IO.FS.writeFile path (
    "theorem simpOnly (a b : Nat) (h : 0 + a = b) : a = b := by\n  simp only [Nat.zero_add] at h\n  exact h\n" ++
    "theorem simpList (a b : Nat) (h : 0 + a = b) : a = b := by\n  simp [Nat.zero_add] at h\n  exact h\n" ++
    "theorem simpBare (a b : Nat) (h : 0 + a = b) : a = b := by\n  simp at h\n  exact h\n" ++
    "theorem rwAt (a b : Nat) (h : 0 + a = b) : a = b := by\n  rw [Nat.zero_add] at h\n  exact h\n" ++
    "theorem mergeGoal (a b : Nat) (h : a = b) : a + 0 = 0 + b := by\n  rw [Nat.add_zero, Nat.zero_add,]\n  rw [h]\n" ++
    "theorem mergeHyp (a b : Nat) (h : a + 0 = 0 + b) : b = a := by\n" ++
    "  rw [Nat.add_zero] at h\n  rw [Nat.zero_add] at h\n  exact h.symm\n" ++
    "theorem different (a b : Nat) (h : 0 + a = b) (h' : a = b) : a = b := by\n" ++ different ++
    "theorem commented (a : Nat) : a + 0 = 0 + a := by\n" ++ commented ++
    "theorem sameLine (a : Nat) : a + 0 = 0 + a := by\n" ++ sameLine ++
    "theorem wide (a b : Nat) (h : a = b) : a + 0 = 0 + b := by\n" ++ wide)
  -- Strict about speed: these commands take a few heartbeats each.
  let o ← run #["--compress", "--rules", "simpaUsing,rwaAt,mergeRw", "--apply", path.toString] r
    (env := #[("LEANPERF_PAIR_MODEL", some ""), ("LEANPERF_TOLERANCE", some "0")])
  ok o; hasErr o "rwaAt:"; hasErr o "mergeRw:"
  let t ← IO.FS.readFile path
  -- `simpa using h` elaborates more slowly here than `simp at h` and `exact h`, so the two steps
  -- stay: no rewrite may make a proof slower. `rwa` and one `rw` are faster than their steps.
  checkNot (has o.err "simpaUsing:") o.err
  for s in ["  simp only [Nat.zero_add] at h\n  exact h\n", "  simp at h\n  exact h\n",
      "  rwa [Nat.zero_add] at h\n", "  rw [Nat.add_zero, Nat.zero_add, h]\n",
      "  rw [Nat.add_zero, Nat.zero_add] at h\n  exact h.symm\n", different, commented, sameLine, wide] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- A theorem that only one other uses folds into it as a `have`, by plain name or by dot notation;
    one that two theorems use stays. A wrapper that only applies another theorem takes its proof. -/
def foldedHelpers : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Fold.lean"
  let shared := "theorem sharedFoldStep (a : Nat) : a + 0 = a := Nat.add_zero a\n"
  IO.FS.writeFile path ("class FoldChain (n : Nat) where\n  witness : True\n" ++
    "instance : FoldChain 0 := ⟨True.intro⟩\n" ++
    "instance {n : Nat} [FoldChain n] : FoldChain (Nat.succ n) := ⟨True.intro⟩\n" ++
    "theorem foldStep (a : Nat) : a + 0 = a := Nat.add_zero a\n" ++
    "theorem foldUser (b : Nat) : b + 0 = b := by\n  rw [foldStep]\n" ++
    "structure FoldBox where\n  val : Nat\n" ++
    "theorem FoldBox.valNe (x : FoldBox) (h : 0 < x.val) : x.val ≠ 0 := Nat.pos_iff_ne_zero.1 h\n" ++
    "theorem foldDot (x : FoldBox) (h : 0 < x.val) : x.val ≠ 0 := x.valNe h\n" ++ shared ++
    "theorem sharedA (b : Nat) : b + 0 = b := by rw [sharedFoldStep]\n" ++
    "theorem sharedB (b : Nat) : b + 0 = b := sharedFoldStep b\n" ++
    "theorem baseFold (n : Nat) : 0 + n = n := by simp\n" ++
    "theorem wrapFold (n : Nat) : 0 + n = n := baseFold n\n" ++
    "theorem useBaseFold (m : Nat) : 0 + m = m := by rw [baseFold]\n" ++
    "theorem baseIffFold {p : Prop} : p ↔ p := Iff.rfl\n" ++
    "theorem wrapIffFold {p : Prop} : p ↔ p := baseIffFold\n" ++
    "theorem useIffFold (p : Prop) (h : p) : p := baseIffFold.mp h\n" ++
    "theorem notedStep (a : Nat) : 0 + a = a := by\n  -- the addition reduces\n  simp\n" ++
    "theorem notedUser (b : Nat) : 0 + b = b := notedStep b\n" ++
    "theorem notedUser2 (b : Nat) : b = 0 + b := (notedUser b).symm\n" ++
    -- The slowest proof, which the folds above leave the slowest.
    "set_option maxRecDepth 8192 in\nset_option synthInstance.maxSize 8192 in\n" ++
    "set_option synthInstance.maxHeartbeats 0 in\n" ++
    "theorem slowestFold : True := (inferInstance : FoldChain 2400).witness\n")
  let o ← run #["--compress", "--rules", "foldHelper", "--apply", path.toString] r
  ok o; hasErr o "foldHelper:"
  let t ← IO.FS.readFile path
  for s in ["theorem foldUser (b : Nat) : b + 0 = b := by\n  have h0 (a : Nat) : a + 0 = a := Nat.add_zero a\n  rw [h0]\n",
      "x.val ≠ 0 := by\n  have h0 (x : FoldBox) (h : 0 < x.val) : x.val ≠ 0 := Nat.pos_iff_ne_zero.1 h\n  exact h0 x h\n",
      shared, "theorem wrapFold (n : Nat) : 0 + n = n := by simp\n", "rw [wrapFold]",
      -- A use with a field after the name moves to the wrapper too.
      "theorem wrapIffFold {p : Prop} : p ↔ p := Iff.rfl\n", ":= wrapIffFold.mp h\n",
      -- A comment in a proof moves with it.
      "  -- the addition reduces\n"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  for s in ["theorem foldStep", "theorem FoldBox.valNe", "theorem baseFold", "theorem baseIffFold",
      "theorem notedStep"] do
    check (!has t s) s!"{s} should be folded\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- A build proves theorems in parallel: two slow proofs stay apart, unless one only applies the
    other. -/
def foldParallel : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "FoldParallel.lean"
  let setup := "set_option maxRecDepth 8192\nset_option synthInstance.maxHeartbeats 0\n" ++
    "set_option synthInstance.maxSize 8192\n" ++
    "class Chain (n : Nat) where\n  witness : True\n" ++
    "instance : Chain 0 := ⟨True.intro⟩\n" ++
    "instance {n : Nat} [Chain n] : Chain (Nat.succ n) := ⟨True.intro⟩\n" ++
    "class Other (n : Nat) where\n  witness : True\n" ++
    "instance : Other 0 := ⟨True.intro⟩\n" ++
    "instance {n : Nat} [Other n] : Other (Nat.succ n) := ⟨True.intro⟩\n"
  let slow := "theorem slowStep : True := (inferInstance : Chain 2400).witness\n" ++
    "theorem slowUser : True ∧ True := ⟨slowStep, (inferInstance : Other 2400).witness⟩\n"
  IO.FS.writeFile path (setup ++ slow ++
    "theorem slowBase : True := (inferInstance : Chain 2400).witness\n" ++
    "theorem slowWrap : True := slowBase\n")
  let o ← run #["--compress", "--rules", "foldHelper", "--apply", path.toString] r
  ok o
  let t ← IO.FS.readFile path
  check (t == setup ++ slow ++ "theorem slowWrap : True := (inferInstance : Chain 2400).witness\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- A repeated expensive search gets a checked shortcut, and a cheap module gets no edit. -/
def shortcutInstances : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Shortcut.lean"
  let options := "set_option maxRecDepth 8192\nset_option synthInstance.maxHeartbeats 0\n" ++
    "set_option synthInstance.maxSize 8192\n"
  let setup := options ++
    "class Chain (n : Nat) where\n  witness : True\n" ++
    "instance : Chain 0 := ⟨True.intro⟩\n" ++
    "instance {n : Nat} [Chain n] : Chain (Nat.succ n) := ⟨True.intro⟩\n"
  let uses := "theorem first : True := (inferInstance : Chain 1600).witness\n" ++
    "instance chain1900 : Chain 1900 := ⟨True.intro⟩\n" ++
    "theorem second : True := (inferInstance : Chain 1600).witness\n" ++
    "instance chain1901 : Chain 1901 := ⟨True.intro⟩\n" ++
    "theorem third : True := (inferInstance : Chain 1600).witness\n"
  IO.FS.writeFile path (setup ++ uses)
  let flags := #["--compress", "--rules", "shortcutInstance", "--apply", path.toString]
  let o ← run flags r
  ok o
  hasErr o "shortcutInstance:"
  hasErr o "`Chain 1600`, saving "
  let saved := ((o.err.splitOn "saving ")[1]?.getD "").takeWhile Char.isDigit |>.toString.toNat?
  check (saved.any (· > 0)) o.err
  let result ← IO.FS.readFile path
  check (result == setup ++ "instance : Chain 1600 := inferInstance\n\n" ++ uses) result
  ok (← sh "lake" #["env", "lean", path.toString] r)
  let localSetup := options ++
    "namespace Local\nclass Seed (α : Type) where\n  witness : True\n" ++
    "class Chain (α : Type) (n : Nat) where\n  witness : True\n" ++
    "instance {α : Type} [h : Seed α] : Chain α 0 := ⟨h.witness⟩\n" ++
    "instance {α : Type} {n : Nat} [h : Chain α n] : Chain α (Nat.succ n) := ⟨h.witness⟩\n" ++
    "section\nvariable (α : Type) [seed : Seed α]\ninclude seed\n\n"
  let localUses := String.join ((List.range 8).map fun i =>
    s!"theorem use{i} : True := (inferInstance : Chain α 1600).witness\n") ++ "end\nend Local\n"
  IO.FS.writeFile path (localSetup ++ localUses)
  let o ← run flags r
  ok o
  hasErr o "`Chain α 1600`, saving "
  let result ← IO.FS.readFile path
  let expected := "instance {α : Type} [seed : Seed α] : Chain α 1600 := inferInstance\n\n"
  check (result == localSetup ++ expected ++ localUses) result
  ok (← sh "lake" #["env", "lean", path.toString] r)
  -- `Chain Box 1600` does not say which `Box`: only the explicit printing elaborates.
  let boxed := options ++
    "namespace Boxed\nclass Chain (α : Type) (n : Nat) where\n  witness : True\n" ++
    "instance {α : Type} : Chain α 0 := ⟨True.intro⟩\n" ++
    "instance {α : Type} {n : Nat} [Chain α n] : Chain α (Nat.succ n) := ⟨True.intro⟩\n" ++
    "def Box {k : Nat} : Type := Fin k\n\n"
  let boxedUses := String.join ((List.range 3).map fun i =>
    s!"theorem use{i} : True := (inferInstance : Chain (@Box 5) 1600).witness\n") ++ "end Boxed\n"
  IO.FS.writeFile path (boxed ++ boxedUses)
  let o ← run flags r
  ok o
  hasErr o "`Chain Box 1600`, saving "
  let result ← IO.FS.readFile path
  check (has result "instance : Chain (Box (k := 5)) 1600 := inferInstance\n") result
  check (result.endsWith boxedUses) result
  ok (← sh "lake" #["env", "lean", path.toString] r)
  -- One search, which fails through `Chain 4000` before it finds `cheapTarget`: a shortcut that
  -- searches once saves nothing, and one that names the answer saves the search.
  let detour := options ++
    "class Chain (n : Nat) where\n  witness : True\n" ++
    "instance {n : Nat} [Chain n] : Chain (Nat.succ n) := ⟨True.intro⟩\n" ++
    "class Target where\n  witness : True\n" ++
    "instance (priority := low) cheapTarget : Target := ⟨True.intro⟩\n" ++
    "instance [Chain 4000] : Target := ⟨True.intro⟩\n\n"
  let detourUse := "theorem use : True := (inferInstance : Target).witness\n"
  IO.FS.writeFile path (detour ++ detourUse)
  let o ← run flags r
  ok o
  hasErr o "`Target`, saving "
  let result ← IO.FS.readFile path
  check (result == detour ++ "instance : Target := cheapTarget\n\n" ++ detourUse) result
  ok (← sh "lake" #["env", "lean", path.toString] r)
  let cheap := "theorem cheap : True := trivial\n"
  IO.FS.writeFile path cheap
  let o ← run flags r
  ok o
  hasErr o "0 edits"
  check ((← IO.FS.readFile path) == cheap) o.err

/-- A build elaborates each theorem's proof in a task of its own, where an instance found in an
    earlier proof is searched for again. LeanPerf measures each theorem as the build pays it. -/
def buildCaching : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Cached.lean"
  IO.FS.writeFile path ("set_option maxRecDepth 8192\nset_option synthInstance.maxHeartbeats 0\n" ++
    "set_option synthInstance.maxSize 8192\nclass Chain (n : Nat) where\n  witness : True\n" ++
    "instance : Chain 0 := ⟨True.intro⟩\n" ++
    "instance {n : Nat} [Chain n] : Chain (Nat.succ n) := ⟨True.intro⟩\n" ++
    String.join ((List.range 3).map fun i =>
      s!"theorem use{i} : True := (inferInstance : Chain 2400).witness\n"))
  let o ← run #["--count", "--top", "3", path.toString] r
  ok o
  -- The table's rows: milliseconds, heartbeats, declaration.
  let costs := (o.out ++ o.err).splitOn "\n" |>.filterMap fun l =>
    if has l ": use" then ((l.splitOn " ").filter (· ≠ "") |>.flatMap (·.splitOn "\t"))[1]?.bind (·.toNat?)
    else none
  check (costs.length == 3) (o.out ++ o.err)
  let most := costs.foldl max 0
  check (most > 0 && costs.all (2 * · ≥ most)) s!"each use should pay for its search: {costs}"
  -- The three proofs run beside each other, and one of them ends the build.
  hasOut o "in commands that run in order; it ends with the proof of `use"
  -- `LEANPERF_DEBUG=time` says where the time went. A file analyzed before is answered from cache.
  let timed := r / "Fixture" / "Timed.lean"
  IO.FS.writeFile timed "theorem timedTrue : True := trivial\n"
  let o ← run #["--count", timed.toString] r (env := #[("LEANPERF_PAIR_MODEL", some ""), ("LEANPERF_DEBUG", some "time")])
  ok o; hasErr o ": elaboration "

/-- A later run skips the commands whose lints proposed nothing, until they change: after the
    first run removes a `have` from `cleanA`, the second lints only `cleanA`. -/
def cleanCommands : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Clean.lean"
  IO.FS.writeFile path ("theorem cleanA (n : Nat) : n = n := by\n  have h : 1 = 1 := rfl\n  rfl\n\n" ++
    "theorem cleanB (n : Nat) : n + 0 = n := by simp\n\ntheorem cleanC (n : Nat) : 0 + n = n := by simp\n")
  let env := #[("LEANPERF_PAIR_MODEL", some ""), ("LEANPERF_DEBUG", some "time")]
  let flags := #["--compress", "--rules", "unusedHave", "--apply", path.toString]
  let o ← run flags r (env := env)
  ok o; hasErr o "unusedHave:"; hasErr o ": 0 commands whose lints proposed nothing before"
  let o ← run flags r (env := env)
  ok o; hasErr o ": 2 commands whose lints proposed nothing before"
  -- Other rules are other settings.
  let o ← run #["--compress", "--rules", "unusedHave,unneededStep", path.toString] r (env := env)
  ok o; hasErr o ": 0 commands whose lints proposed nothing before"

/-- A `Try this:` suggestion that Lean wrapped at its own width keeps parsing where it lands: after
    an inline `by`, its second line moves past the tactic block's column (issue #1). -/
def wrappedSuggestions : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Wrapped.lean"
  IO.FS.writeFile path ("theorem aux (a b : Nat) (h : a = b) (_ _ _ _ _ _ : True) :\n" ++
    "    (0 + a) * 1 + 0 - 0 = b * 1 + 0 * a ∧ (a = a ∨ False) := by\n  subst h; simp\n\n" ++
    "theorem wrapped (a b : Nat) (h : a = b) : a = b := by\n" ++
    "  have key : a = b := by simpa using aux a b h trivial trivial trivial trivial trivial trivial\n" ++
    "  exact key\n")
  -- Without `--check`, so that only the placement keeps the file parsing.
  let o ← run #["--tactics", "--apply", path.toString] r
  ok o
  let t ← IO.FS.readFile path
  check (has t "by simpa only [" && has t "using\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Locals a proof binds get the shortest free names; the statement's binders keep theirs. -/
def shortenedNames : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Names.lean"
  IO.FS.writeFile path ("theorem renamed (a b : Nat) (h : a = b) : b = a ∧ b = a := by\n" ++
    "  have symmetric_fact : b = a := h.symm\n  exact ⟨symmetric_fact, symmetric_fact⟩\n")
  let o ← run #["--compress", "--rules", "shortNames", "--apply", path.toString] r
  ok o; hasErr o "shortNames:"
  let t ← IO.FS.readFile path
  check (has t "(h : a = b) : b = a ∧ b = a := by\n  have s : b = a := h.symm\n  exact ⟨s, s⟩\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Two adjacent steps become one when the rest of the block still closes the goal with it, and a
    run of steps shrinks to one step by step. -/
def contractedPairs : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Pairs.lean"
  let kept := "theorem kept (a b : Nat) (h : a = b) : b = a := by\n  subst h\n  rfl\n"
  IO.FS.writeFile path ("theorem rws (a b : Nat) (h : a = b) : 0 + a + 0 = b := by\n" ++
    "  rw [Nat.add_zero]\n  rw [Nat.zero_add]\n  exact h\n" ++
    "theorem intros (p q : Prop) (hq : q) : p → p → q := by\n  intro x\n  intro y\n  exact hq\n" ++
    "theorem single (p q : Prop) (hq : q) : p → q := by\n  intro x\n  exact hq\n" ++ kept)
  let o ← run #["--compress", "--rules", "contractPair", "--apply", path.toString] r
  ok o; hasErr o "contractPair:"
  let t ← IO.FS.readFile path
  -- One step in place of two, though `exact fun x y ↦ hq` takes more bytes than its two steps.
  -- `exact fun x ↦ hq` takes as many bytes as `intro x` and `exact hq`, and one step fewer.
  for s in ["  rw [Nat.add_zero, Nat.zero_add]\n  exact h\n", "  exact fun x y ↦ hq\n",
      "p → q := by\n  exact fun x ↦ hq\n", kept] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)
  -- The dictionary that comes with LeanPerf, used when no proposer is named, goes on: it knows
  -- steps for `rw [L]` before `exact h`, such as `rwa [L]`.
  let o ← run #["--compress", "--rules", "contractPair", "--apply", path.toString] r (env := #[])
  ok o
  let t ← IO.FS.readFile path
  check (!has t "  exact h\n" && has t "  exact fun x y ↦ hq\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Compare ordered candidates from both dictionary matchers on examples of each window size. -/
def dictionaryEquivalence : IO Unit := do
  let r ← root
  let examples (name : String) : IO (Array (Array String)) := do
    let contents ← IO.FS.readFile (r / "data" / name)
    contents.lines.toArray.mapM fun line =>
      IO.ofExcept (Json.parse line.toString >>= (·.getObjValAs? (Array String) "steps"))
  let rule ← examples "rule-examples.jsonl"
  let speed ← examples "speed-examples.jsonl"
  let env := #[("LEANPERF_PAIR_NEXT", some ""), ("LEANPERF_PAIR_URL", some "http://127.0.0.1:1"),
    ("LEANPERF_PAIR_DICT", none), ("LEANPERF_SPEED_DICT", none),
    ("LEANPERF_PAIR_DICT_N", none), ("LEANPERF_PAIR_DICT_MIN", none)]
  let compare (req : Json) (overrides : Array (String × Option String) := #[]) := do
    let env := env ++ overrides
    let py ← IO.Process.output { cmd := (r / "scripts" / "pair-dict").toString, cwd := r, env }
      (some req.compress)
    check (py.exitCode == 0) py.stderr
    let native ← run #["--pair-candidates"] r (some req.compress) env
    ok native
    let candidates (text : String) :=
      IO.ofExcept (Json.parse text >>= (·.getObjValAs? (Array String) "candidates"))
    let expected ← candidates py.stdout
    let actual ← candidates native.out
    check (actual == expected) s!"{req.compress}\nPython: {py.stdout}\nLean: {native.out}"
    return actual
  for width in [2, 3] do
    let rows := rule.filter (·.size == width)
    check (rows.size ≥ 104) s!"too few {width}-step examples"
    for i in [:104] do
      discard <| compare (Json.mkObj [("steps", toJson rows[i * rows.size / 104]!)])
  for steps in speed do
    discard <| compare (Json.mkObj [("kind", "speed"), ("steps", toJson steps)])
  -- The repeated hole compares tokens and renders the whitespace from its first occurrence.
  withTemp fun d => do
    let path := d / "rules"
    let row := r#"{"patterns":[[["l","copy"],["h",0],["l","<|>"],["l","ζηₓ.٢"],["l","٧.٥"]],"# ++
      r#"[["l","again"],["h",0]]],"merged":[["l","exact",""],["h",0,"\t"]],"support":2}"#
    IO.FS.writeFile path (row ++ "\n")
    let req := Json.mkObj [("first", "　copy αᵥ.₅  β <|> ζηₓ.٢ ٧.٥"), ("second", "again αᵥ.₅\tβ")]
    let actual ← compare req #[("LEANPERF_PAIR_DICT", some path.toString)]
    check (actual == #["exact\tαᵥ.₅  β"]) s!"unexpected candidates for {req.compress}"

/-- Where no two steps merge, three can: the peephole window grows to three steps, and a proposer
    sees all of them. -/
def contractedTriples : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Triples.lean"
  IO.FS.writeFile path ("theorem three (a b : Nat) (h : a = b) : a + 0 = b := by\n" ++
    "  have h' := h\n  rw [Nat.add_zero]\n  exact h'\n")
  -- A proposer that only answers windows of three steps.
  let script := r / "triples.sh"
  IO.FS.writeFile script ("#!/bin/sh\npython3 -c 'import json,sys; r=json.load(sys.stdin); " ++
    "print(json.dumps({\"candidates\": [\"omega\"] if len(r[\"steps\"]) == 3 else []}))'\n")
  discard <| sh "chmod" #["+x", script.toString] r
  let o ← run #["--compress", "--rules", "contractPair", "--apply", path.toString] r
    (env := #[("LEANPERF_PAIR_MODEL", some script.toString)])
  ok o; hasErr o "contractPair:"
  let t ← IO.FS.readFile path
  check (has t "a + 0 = b := by\n  omega\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- `--only` limits the passes to the declarations it names; the others are only elaborated. -/
def onlyNamed : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Only.lean"
  let body := " (p q : Prop) (hq : q) : p → p → q := by\n  intro x\n  intro y\n  exact hq\n"
  IO.FS.writeFile path ("theorem chosen" ++ body ++ "theorem other" ++ body)
  let o ← run #["--compress", "--rules", "contractPair", "--only", "chosen", "--apply", path.toString] r
  ok o
  let t ← IO.FS.readFile path
  check (has t ("theorem other" ++ body) && !has t ("theorem chosen" ++ body)) t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- A proposer is any command; Lean decides which of its rewrites to keep. The first round has only
    unsound or failing candidates, and the second, sent their errors, a correct one. -/
def proposedRewrites : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Propose.lean"
  let short := "theorem short (n : Nat) : n = n := rfl\n"
  IO.FS.writeFile path ("/-- The docstring stays. -/\ntheorem long (a b : Nat) (h : a = b) : b + 0 = a := by\n" ++
    "  have h1 : b = a := h.symm\n  have h2 : b + 0 = b := Nat.add_zero b\n  have h3 : a = a := rfl\n" ++
    "  rw [h2]\n  exact h1\n" ++ short)
  let sig := "theorem long (a b : Nat) (h : a = b) : b + 0 = a"
  let script := r / "propose.sh"
  IO.FS.writeFile script ("#!/bin/sh\ninput=$(cat)\nprintf '%s' \"$input\" >> " ++ (r / "requests.log").toString ++
    "\necho >> " ++ (r / "requests.log").toString ++ "\ncase \"$input\" in\n" ++
    "  *'\"round\":0'*) echo '{\"candidates\": [\"axiom long (a b : Nat) (h : a = b) : b + 0 = a\", " ++
    "\"" ++ sig ++ " := sorry\", \"theorem long (a b : Nat) : True := trivial\", \"" ++ sig ++ " := by simp\"]}' ;;\n" ++
    "  *) echo '{\"candidates\": [\"" ++ sig ++ " := by omega\"]}' ;;\nesac\n")
  discard <| sh "chmod" #["+x", script.toString] r
  let o ← run #["--propose", script.toString, "--apply", path.toString] r
  ok o; hasErr o "rewrite:"
  let t ← IO.FS.readFile path
  check (has t ("/-- The docstring stays. -/\n" ++ sig ++ " := by omega\n" ++ short)) t
  let log ← IO.FS.readFile (r / "requests.log")
  -- One theorem was long enough to send, and the second request carried the errors of the first.
  check (((log.splitOn "\n").filter (!·.isEmpty)).length == 2) log
  check (has log "\"round\":1" && has log "unsolved goals" && !has log "theorem short") log
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- A helper that only the next theorem uses, and that no other module mentions, may be folded in;
    a candidate that drops the theorem the group must keep is rejected. -/
def proposedGroups : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Group.lean"
  let helper := "theorem helper (a b : Nat) (h : a = b) : b = a := by\n  have h1 : b = a := h.symm\n  exact h1\n"
  let main := "theorem main (a b : Nat) (h : a = b) : b + 0 = a := by\n  have h2 : b + 0 = b := Nat.add_zero b\n" ++
    "  rw [h2]\n  exact helper a b h\n"
  IO.FS.writeFile path (helper ++ "\n" ++ main)
  let sig := "theorem main (a b : Nat) (h : a = b) : b + 0 = a"
  let script := r / "propose.sh"
  IO.FS.writeFile script ("#!/bin/sh\ninput=$(cat)\nprintf '%s\\n' \"$input\" >> " ++ (r / "requests.log").toString ++
    "\nprintf '%s\\n' '{\"candidates\": [\"theorem helper (a b : Nat) (h : a = b) : b = a := h.symm\", " ++
    "\"theorem extra : True := trivial\\n" ++ sig ++ " := by omega\", \"" ++ sig ++ " := by omega\"]}'\n")
  discard <| sh "chmod" #["+x", script.toString] r
  let o ← run #["--propose", script.toString, "--apply", path.toString] r
  ok o; hasErr o "helper lemma"
  let t ← IO.FS.readFile path
  check (t == sig ++ " := by omega\n") t
  check (has (← IO.FS.readFile (r / "requests.log")) "\"free\":[\"helper\"]") "no free helper"
  ok (← sh "lake" #["env", "lean", path.toString] r)

def unneededSteps : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Steps2.lean"
  let needed := "theorem needed (a b : Nat) (h : a = b) : b = a := by\n  subst h\n  rfl\n"
  IO.FS.writeFile path ("theorem detour (a b : Nat) (h : a = b) : a + 0 = b := by\n  have h' : b = a := h.symm\n" ++
    "  rw [Nat.add_zero]\n  exact h\n" ++ needed)
  let o ← run #["--compress", "--rules", "unneededStep", "--apply", path.toString] r
  ok o; hasErr o "unneededStep:"
  let t ← IO.FS.readFile path
  -- `a + 0` reduces to `a`, so `exact h` alone closes the goal.
  check (has t "a + 0 = b := by\n  exact h\n" && has t needed) t
  ok (← sh "lake" #["env", "lean", path.toString] r)

def noOpSteps : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "NoOpSteps.lean"
  let before := "theorem noOps (a b : Nat) (h : 0 + a = b) : a = b := by\n" ++
    "  skip\n  try rfl\n  simp only [Nat.zero_add] at h\n  try simp only [Nat.zero_add] at h\n  exact h\n"
  let after := "theorem noOps (a b : Nat) (h : 0 + a = b) : a = b := by\n" ++
    "  simp only [Nat.zero_add] at h\n  exact h\n"
  let kept := "theorem changes (a b : Nat) (h : a = b) (hb : b > 0) : True → a > 0 := by\n" ++
    "  intro x\n  have hc := hb\n  rw [h]\n  classical\n  exact hc\n" ++
    "theorem structureAndComments : True := by\n" ++
    "  (\n    skip\n  )\n  skip <;> skip\n  skip -- keep this comment\n  exact True.intro\n"
  IO.FS.writeFile path (before ++ kept)
  let o ← run #["--compress", "--rules", "noOpStep", "--apply", path.toString] r
  ok o; hasErr o "noOpStep:"
  let t ← IO.FS.readFile path
  check (t == after ++ kept) t
  ok (← sh "lake" #["env", "lean", path.toString] r)

def duplicateHaves : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "DuplicateHaves.lean"
  let typed := "theorem typed (P : Prop) (h₀ : P) : P ∧ P := by\n"
  let inferred := "theorem inferred (a b : Nat) (h : a = b) : b = a := by\n"
  let escaped := "theorem escaped («by» : True) : True := by\n"
  let sameName := "theorem sameName (h : True) : True := by\n"
  let kept := "theorem shadowed (h₀ : True) : Nat → True := by\n" ++
    "  have dup : True := True.intro\n  intro h₀\n  exact dup\n" ++
    "theorem interveningBinder (h₀ : True) : True := by\n" ++
    "  have dup : True := True.intro\n  have f : True → True := fun h₀ => h₀\n  exact dup\n" ++
    "theorem inaccessible : True → True := by\n" ++
    "  intro _\n  have dup : True := True.intro\n  exact dup\n" ++
    "def SameTrue : Prop := True\n" ++
    "theorem distinctType (h : True) : SameTrue := by\n  have x : SameTrue := h\n  exact x\n" ++
    "theorem needsDuplicate (h : True) : True := by\n" ++
    "  have dup : True := True.intro\n  clear h\n  assumption\n"
  IO.FS.writeFile path (typed ++ "  have dup : P := h₀\n  refine ⟨dup, ?_⟩\n" ++
    "  exact (fun dup : P => dup) dup\n" ++ inferred ++ "  have dup := h\n  exact dup.symm\n" ++
    escaped ++ "  have dup := «by»\n  exact dup\n" ++ sameName ++ "  have h := h\n  exact h\n" ++ kept)
  let o ← run #["--compress", "--rules", "duplicateHave", "--apply", path.toString] r
  ok o; hasErr o "duplicateHave:"
  check (count o.err "duplicateHave:" == 4) o.err
  let t ← IO.FS.readFile path
  check (t == typed ++ "  refine ⟨h₀, ?_⟩\n  exact (fun dup : P => dup) h₀\n" ++
    inferred ++ "  exact h.symm\n" ++ escaped ++ "  exact «by»\n" ++ sameName ++ "  exact h\n" ++ kept) t
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- Mathlib's `lemma` is a separate command whose macro expands to `theorem`. -/
def lemmaDeclarations : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Lemmas.lean"
  IO.FS.writeFile path ("import Lean\nopen Lean in\n" ++
    "syntax (name := lemma) declModifiers group(\"lemma \" declId ppIndent(declSig) declVal) : command\n" ++
    "open Lean in\n@[macro «lemma»] def expandLemma : Macro := fun stx =>\n" ++
    "  let stx := stx.modifyArg 1 fun stx =>\n" ++
    "    let stx := stx.modifyArg 0 (mkAtomFrom · \"theorem\" (canonical := true))\n" ++
    "    stx.setKind ``Parser.Command.theorem\n" ++
    "  pure <| stx.setKind ``Parser.Command.declaration\n" ++
    "lemma pruned (n : Nat) : n = n := by\n  have unused : True := True.intro\n  rfl\n")
  let o ← run #["--compress", "--rules", "unusedHave", "--apply", path.toString] r
  ok o; hasErr o "unusedHave:"
  let t ← IO.FS.readFile path
  check (has t "lemma pruned (n : Nat) : n = n := by\n  rfl\n") t
  ok (← sh "lake" #["env", "lean", path.toString] r)

def unusedInstances : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Binders.lean"
  IO.FS.writeFile path ("class Fancy (n : Nat) : Prop where ok : True\n" ++
    "class Needed (n : Nat) : Prop where pos : 0 < n\n" ++
    "def Dec (p : Prop) [Decidable p] : Bool := decide p\n" ++
    "theorem loose (n : Nat) [Fancy n] [Needed n] : 0 < n := Needed.pos\n" ++
    -- The statement uses the instance, so another instance would change what it says.
    "theorem depends (p : Prop) [Decidable p] (h : Dec p = true) : Dec p = true := h\n" ++
    "theorem named (n : Nat) [inst : Fancy n] : True := trivial\n" ++
    "theorem positional (n : Nat) [Fancy n] : True := trivial\n" ++
    "example : True := @positional 3 ⟨trivial⟩\n" ++
    "theorem multiline (n : Nat)\n    [Fancy n]\n    [Needed n] : 0 < n := Needed.pos\n")
  let o ← run #["--compress", "--rules", "unusedInstance", "--apply", path.toString] r
  ok o; hasErr o "2 edits"
  let t ← IO.FS.readFile path
  for s in ["theorem loose (n : Nat) [Needed n] : 0 < n", "[Decidable p] (h : Dec p = true)",
      "[inst : Fancy n]", "theorem positional (n : Nat) [Fancy n]", "theorem multiline (n : Nat)\n    [Needed n] :"] do
    check (has t s) s!"missing {s.quote}\n{t}"
  ok (← sh "lake" #["env", "lean", path.toString] r)

/-- With `--root`, the theorems that matter are those the root needs: a result of a module that
    nothing imports goes too, while definitions stay. -/
def rootedTheorems : IO Unit := withFixture fun r => do
  let lib := r / "Fixture" / "RootLib.lean"
  let top := r / "Fixture" / "RootTop.lean"
  IO.FS.writeFile lib ("def double (n : Nat) : Nat := n + n\n\n" ++
    "theorem double_eq (n : Nat) : double n = n + n := rfl\n\n" ++
    "theorem aside (n : Nat) : n + 0 = n := rfl\n")
  IO.FS.writeFile top ("import Fixture.RootLib\n\n" ++
    "theorem main (n : Nat) : double n = n + n := double_eq n\n\n" ++
    "theorem other (n : Nat) : n = n := rfl\n")
  -- `--check` elaborates each rewritten file against its built imports.
  ok (← sh "lake" #["build"] r)
  let none ← run #["--unused", "--root", "nowhere", "--apply", lib.toString, top.toString] r
  check (none.code != 0) none.err; hasErr none "names no theorem"
  let o ← run #["--unused", "--root", "main", "--check", "--apply", lib.toString, top.toString] r
  ok o; hasErr o "2 edits"
  let (l, t) := (← IO.FS.readFile lib, ← IO.FS.readFile top)
  check (has l "def double" && has l "theorem double_eq" && !has l "aside") l
  check (has t "theorem main" && !has t "theorem other") t
  ok (← sh "lake" #["build"] r)

def unusedTheorems : IO Unit := withFixture fun r => do
  let dead := r / "Fixture" / "Dead.lean"
  let other := r / "Fixture" / "DeadOther.lean"
  IO.FS.writeFile dead ("namespace Dead\n\n/-- Only `chain` uses this. -/\ntheorem helper : True := trivial\n\n" ++
    "theorem chain : True := helper\n\ntheorem used : True := trivial\n\n" ++
    "@[simp] theorem tagged : True := trivial\n\n" ++
    "set_option linter.unusedVariables false in\ntheorem prefixed (h : True) : True := trivial\n\n" ++
    "theorem _root_.Nat.selfEq (n : Nat) : n = n := rfl\n\n" ++
    "theorem commented : True := trivial\n\ntheorem shared : True := trivial\n\nend Dead\n")
  IO.FS.writeFile other "import Fixture.Dead\n\ntheorem otherDead : True := Dead.shared\n"
  IO.FS.writeFile (r / "Fixture" / "DeadUse.lean") ("import Fixture.DeadOther\n\n" ++
    "-- `commented` is mentioned here\ntheorem top : True := Dead.used\n\n" ++
    "example (n : Nat) : n = n := n.selfEq\n")
  -- An unused theorem that another file's unused theorem mentions stays unless both go.
  let alone ← run #["--unused", "--apply", dead.toString] r
  ok alone; hasErr alone "3 edits"
  let t ← IO.FS.readFile dead
  for n in ["helper", "chain", "prefixed", "set_option"] do check (!has t n) s!"{n} remains\n{t}"
  for n in ["used", "tagged", "selfEq", "commented", "shared"] do check (has t n) s!"{n} was deleted\n{t}"
  check (!has t "\n\n\n") t
  let both ← run #["--unused", "--apply", dead.toString, other.toString] r
  ok both; hasErr both "2 edits"
  check (!has (← IO.FS.readFile dead) "shared" && !has (← IO.FS.readFile other) "otherDead") both.err
  ok (← sh "lake" #["build"] r)
  -- Edits in different files are written together or not at all.
  let kept := (← IO.FS.readFile dead).replace "end Dead" "theorem extra : True := trivial\n\nend Dead"
  IO.FS.writeFile dead kept
  IO.FS.writeFile other "import Fixture.Dead\n\ntheorem another : True := trivial\n\nexample : True := by exact\n"
  let failing ← run #["--unused", "--check", "--apply", dead.toString, other.toString] r
  check (failing.code != 0) failing.err; hasErr failing "wrote none"
  check ((← IO.FS.readFile dead) == kept && has (← IO.FS.readFile other) "another") failing.err

/-- Theorems with the same last name in different namespaces are told apart by resolving each
    mention as Lean would. -/
def unusedNamespaces : IO Unit := withFixture fun r => do
  let names := r / "Fixture" / "Names.lean"
  IO.FS.writeFile names ("namespace A\n\ntheorem foo : True := trivial\n\ntheorem bar : True := trivial\n\nend A\n\n" ++
    "namespace B\n\ntheorem foo : True := trivial\n\ntheorem bar : True := trivial\n\ntheorem baz : True := trivial\n\nend B\n\n" ++
    "structure S where\n  x : Nat\n\ntheorem S.qux (s : S) : s.x = s.x := rfl\n\n" ++
    "theorem S.unusedQux (s : S) : s.x = s.x := rfl\n")
  IO.FS.writeFile (r / "Fixture" / "NamesUse.lean") ("import Fixture.Names\n\ntheorem t1 : True := A.foo\n\n" ++
    "namespace B\n\ntheorem t2 : True := bar\n\nend B\n\nexample (s : S) : s.x = s.x := s.qux\n")
  let o ← run #["--unused", "--apply", names.toString] r
  ok o; hasErr o "4 edits"
  let t ← IO.FS.readFile names
  for kept in ["namespace A\n\ntheorem foo", "theorem bar : True := trivial\n\nend B", "S.qux"] do
    check (has t kept) s!"{kept} was deleted\n{t}"
  for gone in ["theorem bar : True := trivial\n\nend A", "namespace B\n\ntheorem foo", "baz", "unusedQux"] do
    check (!has t gone) s!"{gone} remains\n{t}"
  ok (← sh "lake" #["build"] r)

def matchingTypes : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "Search.lean"
  let negative := "theorem mismatch (n m : Nat) (a : Token n) (b : Grant m) : Reward := fallback n m a b\n"
  IO.FS.writeFile path ("axiom Token : Nat → Prop\naxiom Both : Nat → Nat → Prop\naxiom Won : Prop\n" ++
    "axiom Finished : Prop\naxiom Reward : Prop\naxiom win (n : Nat) : Token n → Won\n" ++
    "axiom doneWith (a b : Nat) : Both a b → Finished\n" ++
    "theorem original (a b : Nat) (h : Token a) : Won := win a h\n" ++
    "theorem swapped (b a : Nat) (w : Token a) : Won := win a w\n" ++
    "theorem paired (a b c : Nat) (h : Both a b) : Finished := doneWith a b h\n" ++
    "theorem swapPair (c b a : Nat) (h : Both a b) : Finished := doneWith a b h\n" ++
    "axiom Grant : Nat → Prop\naxiom getReward (n : Nat) : Token n → Grant n → Reward\n" ++
    "theorem grant (n : Nat) (h : Token n) (k : Grant n) : Reward := getReward n h k\n" ++
    "theorem joined (m : Nat) (w : Token m ∧ Grant m) : Reward := getReward _ w.1 w.2\n" ++
    "theorem ambiguous (n m : Nat) (ok : Token n) (permit : Grant n) (decoy : Token m) : Reward := getReward _ ok permit\n" ++
    "axiom fallback (n m : Nat) : Token n → Grant m → Reward\n" ++ negative)
  let o ← run #["--dedup-pass", "elaborate", "--check", "--apply", path.toString] r
  ok o; hasErr o "4 edits"; hasErr o "swapped restates (with arguments reordered) original"
  hasErr o "swapPair restates (with arguments reordered) paired"
  hasErr o "joined is a special case of grant"; hasErr o "ambiguous is a special case of grant"
  check (has (← IO.FS.readFile path) negative) "mismatched indices were accepted"
  ok (← sh "lake" #["env", "lean", path.toString] r)

def lintSelection : IO Unit := withFixture fun r => do
  let list ← run #["--list-lints"] r
  ok list; hasOut list "specialCase\tdedup\t"; hasOut list "unusedHave\tcompress\t"
  let path := r / "Fixture" / "Use.lean"
  let args := #["--dedup-pass", "elaborate", "--check", path.toString]
  let exact ← run (args ++ #["--rules", "duplicate"]) r
  ok exact; hasErr exact "duplicate:"; checkNot (has exact.err "specialCase:") exact.err
  let general ← run (args ++ #["-A", "duplicate"]) r
  ok general; hasErr general "specialCase:"; checkNot (has general.err "duplicate:") general.err
  let invalid ← run (args ++ #["--rules", "unusedHave"]) r
  check (invalid.code == 2) invalid.err
  let p := r / "Fixture" / "Named.lean"
  IO.FS.writeFile p ("theorem named : @Eq.{1} Nat 1 1 := by\n" ++
    "  have unused : True := True.intro\n  rfl\n")
  let pruning ← run #["--compress", "--rules", "unusedHave", "--apply", p.toString] r
  ok pruning; hasErr pruning "unusedHave:"
  check ((← IO.FS.readFile p) == "theorem named : @Eq.{1} Nat 1 1 := by\n  rfl\n") pruning.err

def permutedStatements : IO Unit := withFixture fun r => do
  let permutations (items : List String) := items.foldl (init := [[]]) fun ps x =>
    ps.flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i
  let facts := (permutations ["(h : E a b)", "(i : E b c)", "(j : E c d)"]).toArray
  let mut text := "axiom E : Nat → Nat → Prop\naxiom Target : Prop\naxiom witness : Target\n"
  for (order, n) in (permutations ["a", "b", "c", "d"]).zipIdx do
    text := text ++ s!"theorem path{n} ({" ".intercalate order} : Nat) " ++
      " ".intercalate facts[n % facts.size]! ++ " : Target := witness\n"
  let star := "theorem star (a b c d : Nat) (h : E a b) (i : E a c) (j : E a d) : Target := witness\n"
  let p := r / "Fixture" / "Permutations.lean"
  IO.FS.writeFile p (text ++ star)
  let o ← run #["--dedup-pass", "elaborate", "--rules", "duplicate", "--check", "--apply", p.toString] r
  ok o; hasErr o "23 edits"
  check (has (← IO.FS.readFile p) star) "a star graph matched a directed path"
  ok (← sh "lake" #["env", "lean", p.toString] r)

def publicImportedTheorems : IO Unit := withFixture fun r => do
  IO.FS.writeFile (r / "Fixture" / "PublicFacts.lean") ("module\npublic section\n" ++
    "axiom Mark : Nat → Prop\naxiom allMarked (n : Nat) : Mark n\n" ++
    "theorem mark (n : Nat) : Mark n := allMarked n\n" ++
    "axiom Separate : Prop\naxiom bare : Separate\n")
  ok (← sh "lake" #["build", "Fixture.PublicFacts"] r)
  let p := r / "Fixture" / "Consumer.lean"
  let bare := "theorem fromBare : Separate := bare\n"
  IO.FS.writeFile p ("module\npublic import Fixture.PublicFacts\npublic section\n" ++
    "theorem fixed : Mark 7 := allMarked 7\n" ++
    "theorem copy (n : Nat) : Mark n := allMarked n\n" ++ bare)
  let o ← run #["--dedup-pass", "elaborate", "--check", "--apply", p.toString] r
  ok o; hasErr o "copy restates mark"
  hasErr o "fixed is a special case of mark"
  check (has (← IO.FS.readFile p) bare) "an imported axiom was offered as a theorem"

def predicateClosure : IO Unit := withFixture fun r => do
  let base := r / "Fixture" / "Fold.lean"
  IO.FS.writeFile base ("module\npublic section\naxiom foldNat : List Nat → Nat\n" ++
    "axiom closedFold (p : Nat → Prop) (zero : p 0) (step : ∀ n, p n → p (Nat.succ n)) (l : List Nat) : p (foldNat l)\n" ++
    "theorem fold_ind (p : Nat → Prop) (zero : p 0) (step : ∀ n, p n → p (Nat.succ n)) (l : List Nat) : p (foldNat l) := closedFold p zero step l\n")
  ok (← sh "lake" #["build", "Fixture.Fold"] r)
  let p := r / "Fixture" / "Closure.lean"
  let missing := "theorem missing (xs : List Nat) : Other (foldNat xs) := otherWitness _\n"
  IO.FS.writeFile p ("module\nimport Fixture.Fold\naxiom Closed : Nat → Nat → Prop\naxiom seed (k : Nat) : Closed k 0\n" ++
    "axiom Ready : Nat → Nat → Prop\n" ++
    "axiom prepare (k n : Nat) : Closed k n → Ready k n\n" ++
    "axiom grow (k n : Nat) : Ready k n → Closed k (Nat.succ n)\n" ++
    "theorem atZero (k : Nat) : Closed k 0 := seed k\n" ++
    "theorem step1 (k n : Nat) (h : Closed k n) : Ready k n := prepare k n h\n" ++
    "theorem step2 (k n : Nat) (h : Ready k n) : Closed k (Nat.succ n) := grow k n h\n" ++
    "theorem fromFold (k : Nat) : ∀ xs, Closed k (foldNat xs) := fun xs => closedFold _ (seed _) (fun n h => grow k n (prepare k n h)) xs\n" ++
    "axiom Other : Nat → Prop\naxiom otherWitness (n : Nat) : Other n\n" ++ missing)
  let result ← run #["--dedup-pass", "elaborate", "--rules", "specialCase", "--check", "--apply", p.toString] r
  ok result; hasErr result "fromFold is a special case of fold_ind"
  let text ← IO.FS.readFile p
  let replacement := ((text.splitOn "theorem fromFold").getLast!).splitOn "axiom Other" |>.head!
  check (has replacement "fold_ind" && has replacement "step1" && has replacement "step2") replacement
  check (has text missing) text

def witnessMapping : IO Unit := withFixture fun r => do
  let path := r / "Fixture" / "WitnessMap.lean"
  IO.FS.writeFile path ("axiom A : Type\naxiom B : Type\naxiom P : A → Prop\naxiom Q : B → Prop\n" ++
    "axiom f : A → B\naxiom bridge : ∀ x, P x → Q (f x)\n" ++
    "theorem mapped (source : ∃ x, P x) : ∃ y, Q y := by\n" ++
    "  obtain ⟨x, hx⟩ := source\n  exact ⟨f x, bridge x hx⟩\n" ++
    "axiom T : A → Prop\naxiom step : ∀ x, P x → T x\n" ++
    "theorem same (source : ∃ x, P x) : ∃ y, T y := by\n" ++
    "  obtain ⟨x, hx⟩ := source\n  exact ⟨x, step x hx⟩\n" ++
    "axiom dep : ∀ x, P x → B\naxiom valid : ∀ x hx, Q (dep x hx)\n" ++
    "theorem dependent (source : ∃ x, P x) : ∃ y, Q y := by\n" ++
    "  obtain ⟨x, hx⟩ := source\n  exact ⟨dep x hx, valid x hx⟩\n")
  let o ← run #["--compress", "--rules", "reuseProof", "--check", "--apply", path.toString] r
  ok o
  let text ← IO.FS.readFile path
  check (has text "imp'" && has text "bridge" && has text "imp " && has text "step") text
  let dep := (text.splitOn "theorem dependent").getLast!
  check (!has dep "imp'") dep
  ok (← sh "lake" #["env", "lean", path.toString] r)

def proofFamilies : IO Unit := withFixture fun r => do
  let experiment := (← root) / "experiments" / "ProofFamilies.lean"
  let dir := r / "Family"
  IO.FS.createDirAll dir
  let a := dir / "Left.lean"
  let b := dir / "Right.lean"
  let ctx := r / "Context.lean"
  IO.FS.writeFile ctx "import Lean\ndef pick (T : Type) [Inhabited T] (_ : Unit) : T := default\n"
  let proof := " := by\n  exact Eq.trans (Eq.symm (Eq.refl _)) (Eq.trans (Eq.refl _) (Eq.refl _))\n"
  IO.FS.writeFile a ("theorem leftPick : pick Nat () = pick Nat ()" ++ proof)
  IO.FS.writeFile b ("theorem rightPick : pick Bool () = pick Bool ()" ++ proof)
  let args := #["env", "lean", "--run", experiment.toString]
  let lift := args ++ #["lift", r.toString, ctx.toString, a.toString ++ "#leftPick", b.toString ++ "#rightPick"]
  let pos ← sh "lake" lift (← root)
  ok pos; hasOut pos "[Inhabited R]"; hasOut pos "sharedProof"
  check (has (← IO.FS.readFile a) "pick Nat") "preview modified its input"
  IO.FS.writeFile ctx "import Lean\ndef marked (T : Type) (_ : Unit) : Prop := T = Nat ∨ T = Bool\n"
  IO.FS.writeFile a "theorem leftPick : marked Nat () := Or.inl rfl\n"
  IO.FS.writeFile b "theorem rightPick : marked Bool () := Or.inr rfl\n"
  let neg ← sh "lake" lift (← root)
  hasErr neg "no common single-carrier theorem verified"
  check (neg.code != 0 && neg.out.isEmpty) neg.out

def tests : List (String × IO Unit) := [
  ("checked preview", checkedPreview), ("static apply never loads the project", staticApplyNeverLoadsTheProject),
  ("reflexivity term", reflexivityTerm), ("failed check preserves source", failedCheckPreservesSource),
  ("language server", languageServer), ("cache reuse and invalidation", cacheReuse),
  ("failed or cyclic skeleton retried", failedSkeletonRetried), ("module parts", moduleParts),
  ("workers overlap", workersOverlap), ("concurrent cold builds", concurrentColdBuilds),
  ("relative indices", relativeIndices), ("de Bruijn shadowing", deBruijnShadowing),
  ("shorter keeps shrinking proofs", shorterKeepsShrinking), ("unbuilt project", unbuiltProject),
  ("syntactic pass", syntacticPass), ("auto falls back", autoFallsBack),
  ("syntactic pass runs nothing", syntacticRunsNothing), ("checked apply without a build", checkedApplyWithoutBuild),
  ("check rejects a wrong proof", checkRejectsWrongProof), ("checked apply with a build", checkedApplyWithBuild), ("touched source still built", touchedSourceStillBuilt),
  ("language server, syntax pass", lspSyntax), ("language server, elaborated pass", lspElaborated),
  ("cheaper tactics", tactics), ("proposed speedup", proposedSpeedup),
  ("unneeded seals", unneededSeals), ("tactic cache and dependency skeletons", tacticCache),
  ("parallel tactic replay", parallelReplays), ("arithmetic premise selection", arithmeticPremises),
  ("explicit arithmetic premises", explicitArithmeticPremises),
  ("proof compression", proofCompression), ("repeated goals", repeatedGoals), ("shortcut instances", shortcutInstances), ("build caching", buildCaching), ("clean commands", cleanCommands),
  ("maximum nonoverlapping savings", overlappingSavings), ("signature compression", signatureCompression),
  ("local relation chains", relationChains), ("prune unused local proofs", pruneHaves),
  ("search for an alternative proof", alternativeProof),
  ("no-op tactic steps", noOpSteps), ("duplicate local hypotheses", duplicateHaves),
  ("redundant proof steps", redundantSteps), ("simp erasures", simpErasures), ("shorter blocks", shorterBlocks), ("shorter simp", shorterSimp), ("unneeded steps", unneededSteps), ("redundant ascriptions", redundantAscriptions), ("joined lines", joinedLines), ("stripped comments", strippedComments), ("golf rules", golfRules), ("golf obtain projection", golfObtainProjection), ("golf term compile", golfTermCompile), ("golf tactic pairs", golfTacticPairs), ("folded helpers", foldedHelpers), ("fold keeps proofs parallel", foldParallel), ("wrapped suggestions", wrappedSuggestions), ("contracted pairs", contractedPairs), ("contracted triples", contractedTriples), ("only named declarations", onlyNamed),
  ("dictionary equivalence", dictionaryEquivalence), ("shortened names", shortenedNames), ("proposed rewrites", proposedRewrites), ("proposed groups", proposedGroups), ("lemma declarations", lemmaDeclarations),
  ("unused theorems", unusedTheorems), ("unused theorems for a root", rootedTheorems), ("unused theorems by namespace", unusedNamespaces), ("unused instance arguments", unusedInstances),
  ("type matching with dependent and unused arguments", matchingTypes), ("select named lints", lintSelection),
  ("permuted dependent statements", permutedStatements), ("closure under predicate patterns", predicateClosure),
  ("public imported theorem kinds", publicImportedTheorems), ("checked proof families", proofFamilies),
  ("mapping existential witnesses", witnessMapping)]

def main (args : List String) : IO UInt32 := do
  ok (← sh "lake" #["build", "leanperf"] (← root))
  let mut failed := 0
  for (name, t) in tests do
    if !args.isEmpty && !args.any (has name ·) then continue
    try
      t
      IO.println s!"ok    {name}"
    catch e =>
      IO.println s!"FAIL  {name}: {e}"
      failed := failed + 1
    (← IO.getStdout).flush
  IO.println s!"{failed} failed"
  return if failed > 0 then 1 else 0
