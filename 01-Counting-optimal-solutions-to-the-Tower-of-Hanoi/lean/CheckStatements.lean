module

import Lean
import Lake.Check.Axioms
import Lake.Check.Compare

/-!
Local check for this trusted checkout, including on macOS. Export the selected
declarations, compare statements and dependencies with Lake's library, and
replay the solution with Lean's kernel. For isolated verification of an
untrusted repository, use the standard Linux Comparator workflow.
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

public def main : IO Unit := do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let ch : String ← field cfg "challenge_module"
  let sol : String ← field cfg "solution_module"
  let thms := (← field (α := Array String) cfg "theorem_names").map String.toName
  let axioms := (← field (α := Array String) cfg "permitted_axioms").map String.toName
  let holes : Array String ← field cfg "definition_names"
  unless holes.isEmpty && !thms.isEmpty do
    throw <| IO.userError "Expected theorem targets and no definition holes"
  let primitives := #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
    ``Nat.shiftRight, ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat,
    ``String, ``String.mk, ``Char, ``optParam, ``autoParam, ``semiOutParam, ``outParam]
  let targets := #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] ++ thms ++ axioms ++ primitives
  IO.FS.withTempFile fun hc fc => IO.FS.withTempFile fun hs fs => do
    exportTo ch targets hc
    exportTo sol targets hs
    let c ← readExport fc
    let s ← readExport fs
    IO.ofExcept (Lake.Check.compareAt c s (thms ++ axioms) #[] primitives)
    IO.ofExcept (Lake.Check.checkAxioms s thms #[] axioms)
    let _ ← IO.Process.run { cmd := "leanchecker", args := #["--silent", "--from-export", fs.toString] }
    IO.println s!"Local comparison and kernel replay passed for {thms.size} theorems."
