import Smt
import Smt.Real

/-!
# Checking cvc5 proofs of SMT-LIB files

`Checker.check path` runs cvc5 on the SMT-LIB file `path` through lean-cvc5, with the solver
options of the `smt` tactic, reconstructs the proof with lean-smt, and sends the resulting theorem
to the kernel. The three phases are timed separately and reported as

```
[time] solve: <ms>
[time] reconstruct: <ms>
[time] kernel: <ms>
[result] ok | error | trusted steps
```

On Linux, each phase also reports the CPU time of the process (`[cpu] solve: <ms>`, etc.), read
from `/proc/self/stat` (10 ms resolution): unlike the wall-clock times, it excludes the time spent
waiting, e.g. for files on a shared filesystem.

The design follows abdoo8080/lean-cpc-checker. Use it from a driver file (see
`scripts/check_smt2.sh`, which generates one):

```
import Checker
run_cmd Checker.check "problem.smt2" (coarse := false)
```

`coarse := true` asks cvc5 for the monolithic `ARITH_COVERINGS_UNIV` rule instead of the
fine-grained coverings rules (the `+coarse` option of the tactic). `sturmCert := false` ignores the
Sturm sequences cvc5 ships with algebraic numbers and computes them during checking instead (the
`-sturmCert` option of the tactic).
-/

open Lean Qq

namespace Checker

def printlnAndFlush [ToString α] (a : α) : IO Unit := do
  IO.println a
  (← IO.getStdout).flush

/-- The CPU time (user + system, ms) used so far by this process, from `/proc/self/stat` (fields
14 and 15, in clock ticks, assumed to be 100 per second as on Linux), or `none` if it cannot be
read. -/
def cpuMsNow : IO (Option Nat) := do
  try
    let stat ← IO.FS.readFile "/proc/self/stat"
    -- the command name (field 2) is parenthesized and may contain spaces: count from after it
    let some rest := (stat.splitOn ")").getLast? | return none
    let fields := (rest.splitOn " ").filter (· ≠ "")
    -- `rest` starts at field 3, so fields 14 and 15 are at indices 11 and 12
    match fields[11]? >>= String.toNat?, fields[12]? >>= String.toNat? with
    | some u, some s => return some ((u + s) * 10)
    | _, _ => return none
  catch _ => return none

/-- Prints `[cpu] name: <ms>ms` when both readings are available. -/
def printCpu (name : String) (c0 c1 : Option Nat) : IO Unit := do
  if let (some a, some b) := (c0, c1) then
    printlnAndFlush s!"[cpu] {name}: {b - a}ms"

/-- The outcome of running cvc5 on a query. -/
inductive SolveResult where
  | unsat (pf : cvc5.Proof) (fvs : Array cvc5.Term)
  | sat
  | unknown (reason : String)
  | error (e : cvc5.Error)

/-- The script without its `check-sat`, `get-*` and `exit` commands, so that the checker can run
`check-sat` itself and see the result. Commands are assumed to start at a line beginning. -/
def stripCheckSat (query : String) : String :=
  let dropped := ["(check-sat)", "(exit)", "(get-model)", "(get-proof)", "(get-unsat-core)"]
  "\n".intercalate <| query.splitOn "\n" |>.filter fun l => !dropped.contains l.trim

/-- Runs cvc5 on `query` with the options of the `smt` tactic. On unsat, returns the proof and the
declared constants. -/
def solve (query : String) (coarse : Bool) (solverOptions : List (String × String) := []) :
    IO SolveResult := do
  let r ← cvc5.run (m := IO) do
    let tm ← cvc5.TermManager.new
    let slv ← cvc5.Solver.new tm
    for (opt, val) in Smt.defaultSolverOptions do
      slv.setOption opt val
    slv.setOption "nl-cov-univ-coarse-proof" (toString coarse)
    -- overrides of the tactic's options, e.g. ("simplification", "batch") to let cvc5 substitute
    -- equalities so that problems with a constraint mixing variables become univariate
    for (opt, val) in solverOptions do
      slv.setOption opt val
    let (_, fvs) ← slv.parseCommands (stripCheckSat query)
    let res ← slv.checkSat
    if res.isUnsat then
      let ps ← slv.getProof
      if h : 0 < ps.size then
        return SolveResult.unsat ps[0] fvs
      return SolveResult.error (cvc5.Error.error "expected a proof, got none")
    else if res.isSat then
      return SolveResult.sat
    else
      return SolveResult.unknown res.getUnknownExplanation.toString
  match r with
  | .ok r => return r
  | .error e => return .error e

/-- Declares the SMT-LIB constants as local variables, with their sorts reconstructed by lean-smt,
and runs `k` with the map from SMT-LIB symbols to those variables. -/
def withDeclaredFuns [Inhabited α] (vs : Array cvc5.Term)
    (k : Std.HashMap String Expr → Array Expr → MetaM α) : MetaM α := do
  let ctx : Smt.Reconstruct.Context := {}
  let decls : Array (Name × (Array Expr → MetaM Expr)) := vs.map fun v =>
    (Name.mkSimple v.getSymbol!, fun _ => do
      let (t, _) ← ((Smt.Reconstruct.reconstructSort v.getSort).run ctx).run {}
      return t)
  Meta.withLocalDeclsD decls fun xs => do
    let mut names : Std.HashMap String Expr := {}
    for (v, x) in vs.zip xs do
      names := names.insert v.getSymbol! x
    k names xs

inductive Status where
  | ok
  /-- the reconstruction left trusted steps (closed by `sorry`) -/
  | trusted
  /-- reconstruction failed, or the kernel rejected the proof (the message is logged) -/
  | error
deriving Inhabited

instance : ToString Status where
  toString
    | .ok => "ok"
    | .trusted => "trusted steps"
    | .error => "error"

/-- Reconstructs `pf` and checks the theorem with the kernel. Returns the reconstruction time, the
kernel time, and the status; the CPU times of both phases are printed as `[cpu]` lines. -/
def checkProof (pf : cvc5.Proof) (fvs : Array cvc5.Term) (native : Bool) (sturmCert : Bool := true) :
    MetaM (Nat × Nat × Status) := do
  let c0 ← cpuMsNow
  let t0 ← IO.monoMsNow
  let r ← try
    some <$> withDeclaredFuns fvs fun names xs => do
      let ctx : Smt.Reconstruct.Context := { userNames := names, native, sturmCert, ruleTimes := true }
      let (_, _, type, value, mvs) ← Smt.reconstructProof pf ctx
      for mv in mvs do
        let p : Q(Prop) ← mv.getType
        mv.assign q(sorry : $p)
      let value ← instantiateMVars value
      let value ← Meta.mkLambdaFVars xs value
      let type ← Meta.mkForallFVars xs type
      return (type, value, !mvs.isEmpty)
  catch e =>
    logError m!"reconstruction: {e.toMessageData}"
    pure none
  let t1 ← IO.monoMsNow
  let c1 ← cpuMsNow
  printCpu "reconstruct" c0 c1
  let some (type, value, trusted) := r | return (t1 - t0, 0, .error)
  let decl := Declaration.thmDecl { name := `checked, levelParams := [], type, value }
  let env := (← getEnv).toKernelEnv
  let opts ← getOptions
  -- `lazyPure` forces the kernel call to run here, between the two timestamps; a pure `let`
  -- could be floated by the compiler to its use site below.
  let r ← IO.lazyPure fun _ => env.addDecl opts decl
  let t2 ← IO.monoMsNow
  printCpu "kernel" c1 (← cpuMsNow)
  match r with
  | .error e =>
    logError m!"kernel: {e.toMessageData (← getOptions)}"
    return (t1 - t0, t2 - t1, .error)
  | .ok _ =>
    return (t1 - t0, t2 - t1, if trusted then .trusted else .ok)

/-- Solves and checks the SMT-LIB file at `path`, printing the times and the status. -/
def check (path : String) (coarse := false) (native := false) (sturmCert := true)
    (solverOptions : List (String × String) := []) : Elab.Command.CommandElabM Unit := do
  let query ← IO.FS.readFile path
  let c0 ← cpuMsNow
  let t0 ← IO.monoMsNow
  let r ← solve query coarse solverOptions
  let t1 ← IO.monoMsNow
  printCpu "solve" c0 (← cpuMsNow)
  printlnAndFlush s!"[time] solve: {t1 - t0}ms"
  match r with
  | .error e => printlnAndFlush s!"[result] solver error: {e}"
  | .sat => printlnAndFlush "[result] sat"
  | .unknown r => printlnAndFlush s!"[result] unknown: {r}"
  | .unsat pf fvs =>
    Elab.Command.runTermElabM fun _ => do
      let (tr, tk, status) ← checkProof pf fvs native sturmCert
      printlnAndFlush s!"[time] reconstruct: {tr}ms"
      printlnAndFlush s!"[time] kernel: {tk}ms"
      printlnAndFlush s!"[result] {status}"

end Checker
