module
import Lean
import Lake.Check.Axioms
import Lake.Check.Compare

/-!
Local comparison for a trusted checkout, including on macOS.
Export the two modules separately so the specification never enters the
proof environment. Use Lake's comparison and axiom checks, then replay only
the solution. For sandboxed verification use the Linux Comparator workflow.
-/

open Lean

private def field [FromJson α] (cfg : Json) (key : String) : IO α :=
  IO.ofExcept (cfg.getObjValAs? α key)

private def exportTo (mod : String) (targets : Array Name)
    (handle : IO.FS.Handle) : IO Unit := do
  let proc ← IO.Process.spawn {
    cmd := "leanexport"
    args := #[mod, "--"] ++ targets.map toString
    stdout := .piped
  }
  repeat
    let block ← proc.stdout.read 65536
    if block.isEmpty then break
    handle.write block
  unless (← proc.wait) == 0 do throw <| IO.userError s!"Could not export {mod}"
  handle.flush

private def readExport (file : System.FilePath) : IO LeanExport.ExportedEnv := do
  LeanExport.parseStream (.ofHandle (← IO.FS.Handle.mk file .read))

private def replay (cmd : String) (args : Array String) : IO Unit := do
  let proc ← IO.Process.spawn { cmd, args }
  unless (← proc.wait) == 0 do throw <| IO.userError s!"{cmd} rejected the solution"

public def main : IO Unit := do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let ch : String ← field cfg "challenge_module"
  let sol : String ← field cfg "solution_module"
  let thms := (← field (α := Array String) cfg "theorem_names").map String.toName
  let holes : Array String ← field cfg "definition_names"
  let axioms := (← field (α := Array String) cfg "permitted_axioms").map String.toName
  unless ch == "Challenge" && sol == "PopStack.Infinite" &&
      thms == #[`PopStack.finite_bounds, `PopStack.main_theorem, `PopStack.convergence] && holes.isEmpty do
    throw <| IO.userError "Expected PopStack.finite_bounds, PopStack.main_theorem, PopStack.convergence and no definition holes"
  unless axioms == #[``propext, ``Classical.choice, ``Quot.sound] do
    throw <| IO.userError "Unexpected list of permitted axioms"
  -- The primitive targets used by Lean 4.36.0 in Lake.CLI.Check.
  let primitives := #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
    ``Nat.shiftRight, ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat,
    ``String, ``String.mk, ``Char, ``optParam, ``autoParam, ``semiOutParam, ``outParam]
  let targets := #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] ++ thms ++ axioms ++ primitives
  IO.FS.withTempFile fun hc fc => IO.FS.withTempFile fun hs fs => do
    IO.println "Exporting the standalone specification and the solution."
    exportTo ch targets hc
    -- Include the infinite motion result in the local kernel replay. The three finite
    -- statements above are the independent comparison targets.
    let replayNames := thms.push `PopStack.IID.infinite_motion
    exportTo sol (targets.push `PopStack.IID.infinite_motion) hs
    let c ← readExport fc
    let s ← readExport fs
    IO.ofExcept (Lake.Check.compareAt c s (thms ++ axioms) #[] primitives)
    IO.ofExcept (Lake.Check.checkAxioms s replayNames #[] axioms)
    IO.println "All three PopStack statements and their definitions match the standalone specification."
    IO.println "Replaying the solution with leanchecker."
    replay "leanchecker" #["--silent", "--from-export", fs.toString]
    IO.println "Replaying the solution with con-ron."
    replay "con-ron" #["--verified", "--jobs=1", "--progress=1000", fs.toString]
    IO.println "The three finite statements and infinite motion passed Lean and con-ron replay."
