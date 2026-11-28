import LeanPerf.Dictionary
import LeanPerf.Replay
import Std.Async.DNS
import Std.Async.TCP
import Std.Async.Timer
import Std.Http.Data.URI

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
    (steps : Array String) (kind : Option String := none) (timeout := false) : IO (Array String) := do
  try
    let child ← IO.Process.spawn
      { cmd := "sh", args := #["-c", model], stdin := .piped, stdout := .piped, stderr := .null,
        setsid := timeout }
    let req := Json.mkObj [("statement", statement), ("previous", toJson previous), ("goal", goal),
      ("steps", toJson steps), ("first", toJson (steps[0]?.getD "")), ("second", toJson (steps[1]?.getD ""))]
    let req := kind.elim req fun k => req.setObjVal! "kind" (toJson k)
    let (stdin, child) ← child.takeStdin
    let written ← IO.asTask (prio := .dedicated) do
      try
        stdin.putStr req.compress
        stdin.flush
      catch
        | .resourceVanished .. | .invalidArgument .. => pure ()
        | err => throw err
    let out ← IO.asTask (prio := .dedicated) do
      let text ← try child.stdout.readToEnd finally discard child.wait
      IO.ofExcept (← IO.wait written)
      return text
    let text ← if timeout then do
      let timer ← IO.asTask (prio := .dedicated) do
        for _ in [:600 * 1000 / 250] do
          if ← IO.checkCanceled then break
          IO.sleep 250
        return none
      let result ← IO.waitAny [out.map (·.map some), timer]
      IO.cancel timer
      match ← IO.ofExcept result with
      | some text => pure text
      | none =>
        child.kill
        discard <| IO.wait out
        pure ""
    else IO.ofExcept (← IO.wait out)
    match Json.parse text >>= (·.getObjValAs? (Array String) "candidates") with
    | .ok cs => return cs
    | .error _ => return #[]
  catch _ => return #[]

/-- Check the endpoint's TCP port without sending a model request. -/
private def serving (url : String) : IO Bool := do
  let addr : Option Std.Http.URI.Authority := (Std.Http.URI.parse? url).bind (·.authority)
  let port : UInt16 := match addr.map (·.port) with
    | some (Std.Http.URI.Port.value p) => if p == 0 then 80 else p
    | _ => 80
  let connect : Std.Async.Async Bool := do
    try
      let ips ← match addr.map (·.host) with
        | some (Std.Http.URI.Host.ipv4 ip) => pure #[Std.Net.IPAddr.v4 ip]
        | some (Std.Http.URI.Host.ipv6 ip) => pure #[Std.Net.IPAddr.v6 ip]
        | some (Std.Http.URI.Host.name host) => Std.Async.DNS.getAddrInfo (toString host) (toString port)
        | _ => pure #[Std.Net.IPAddr.v4 (Std.Net.IPv4Addr.ofParts 127 0 0 1)]
      for ip in ips do
        let target : Std.Net.SocketAddress := match ip with
          | .v4 ip => .v4 ⟨ip, port⟩
          | .v6 ip => .v6 ⟨ip, port⟩
        let client ← Std.Async.TCP.Socket.Client.mk
        try
          try
            client.connect target
            return true
          finally client.close
        catch _ => pure ()
      return false
    catch _ => return false
  (Std.Async.Async.race connect (Std.Async.sleep 200 *> pure false)).block

private initialize localModel : Std.Mutex (Option (Option String)) ← Std.Mutex.new none

/-- Find the checkout's local proposer when there is a listener, checking once per process. -/
private def localCommand : IO (Option String) := localModel.atomically do
  if let some result ← get then return result
  let script := (← Dictionary.checkout).map (· / "scripts" / "pair-local")
  let url := (← IO.getEnv "LEANPERF_PAIR_URL").getD "http://127.0.0.1:8090/v1/chat/completions"
  let result ← match script with
    | some script => do
      if (← script.pathExists) && (← serving url) then
        pure (some ("'" ++ script.toString.replace "'" "'\\''" ++ "'"))
      else pure none
    | none => pure none
  set (some result)
  return result

/-- A proposer holds the dictionary and the command, if any, for one pass. -/
structure Proposer where
  private dictionary : Option Dictionary.Matcher := none
  private external : Option String := none
  private speed : Bool := false

/-- Whether this pass has a proposer in addition to its fixed rules. -/
def Proposer.enabled (p : Proposer) : Bool := p.dictionary.isSome || p.external.isSome

/-- Use the default dictionary and its fallback, or the explicitly configured standalone command. -/
def configure (speed := false) : IO Proposer := do
  if let some model ← IO.getEnv "LEANPERF_PAIR_MODEL" then
    return { speed, external := if model.isEmpty then none else some model }
  let dictionary ← try Dictionary.matcher speed catch _ => return { speed }
  -- The speed branch of pair-dict goes straight to the local endpoint.
  let next ← if speed then pure none else IO.getEnv "LEANPERF_PAIR_NEXT"
  let external ← match next with
    | some cmd => pure (if cmd.isEmpty then none else some cmd)
    | none => localCommand
  return { dictionary := some dictionary, external, speed }

/-- Return dictionary candidates before the command's candidates and print goals only for commands. -/
def Proposer.candidates (p : Proposer) (statement : String) (previous : Array String)
    (goal : IO String) (steps : Array String) : IO (Array String) := do
  let native := p.dictionary.elim #[] (·.candidates steps)
  let some model := p.external | return native
  let extra ← modelCandidates model statement previous (← goal) steps
    (kind := if p.speed then some "speed" else none) (timeout := p.dictionary.isSome)
  return native ++ extra.filter (!native.contains ·)

end LeanPerf.StepProposer
