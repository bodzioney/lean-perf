import LeanPerf.Replay

open Lean Elab Meta

namespace LeanPerf.StepProposer

/-- Print the goal recorded before the steps sent to a proposer. -/
def goalText (map : FileMap) (ci : ContextInfo) (mctx : MetavarContext) (goal : MVarId) : IO String := do
  let some decl := mctx.findDecl? goal | return ""
  try
    Replay.inFile map ci decl.lctx do
      setMCtx mctx
      return toString (← ppGoal goal)
  catch _ => return ""

/-- Ask `model` for candidates given the theorem, preceding steps, starting goal, and steps
    to replace. Return an empty array when the command fails. -/
def modelCandidates (model statement : String) (previous : Array String) (goal : String)
    (steps : Array String) (kind : Option String := none) : IO (Array String) := do
  try
    let child ← IO.Process.spawn
      { cmd := "sh", args := #["-c", model], stdin := .piped, stdout := .piped, stderr := .null }
    let req := Json.mkObj [("statement", statement), ("previous", toJson previous), ("goal", goal),
      ("steps", toJson steps), ("first", toJson (steps[0]?.getD "")), ("second", toJson (steps[1]?.getD ""))]
    let req := kind.elim req fun k => req.setObjVal! "kind" (toJson k)
    let child ← do
      let (stdin, child) ← child.takeStdin
      stdin.putStr req.compress
      stdin.flush
      pure child
    let out ← IO.asTask child.stdout.readToEnd
    let _ ← child.wait
    let some text := (out.get).toOption | return #[]
    match Json.parse text >>= (·.getObjValAs? (Array String) "candidates") with
    | .ok cs => return cs
    | .error _ => return #[]
  catch _ => return #[]

/-- `scripts/pair-dict` of the checkout that this program was built in, quoted for `sh`, if it is there. -/
private def defaultProposer : IO (Option String) := do
  let some root := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent) | return none
  let script := root / "scripts" / "pair-dict"
  unless ← script.pathExists do return none
  return some ("'" ++ script.toString.replace "'" "'\\''" ++ "'")

/-- Use the configured step proposer or the checkout's dictionary. An empty command disables it. -/
def command : IO (Option String) := do
  match ← IO.getEnv "LEANPERF_PAIR_MODEL" with
  | some "" => pure none
  | some m => pure (some m)
  | none => defaultProposer

end LeanPerf.StepProposer
