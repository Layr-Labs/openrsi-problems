/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under the Apache 2.0 license in LICENSE.
Original author: Henrik Böving

The primitive targets, quotient handling and kernel replay are adapted from
leanprover/comparator@e3dcf3083fc53d44b27a4431fabf7d43181583f5, Main.lean.
This entry point reads two export streams and reports fixed exit codes.
-/
import Lean
import Comparator
import Export.Parse

open Lean

private def theoremTargets : Array Name :=
  #[`CommitGolf.Challenge.certificate, `CommitGolf.Challenge.submission_matches_artifact]

private def definitionTargets : Array Name := #[`CommitGolf.Challenge.submission]
private def legalAxioms : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
private def quotientTargets : Array Name := #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]

private def primitiveTargets : Array Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq,
  ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList,
  ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char, ``optParam, ``autoParam,
  ``semiOutParam, ``outParam
]

private def exportTargets : Array Name :=
  quotientTargets ++ theoremTargets ++ legalAxioms ++ primitiveTargets ++ definitionTargets

private def acceptsKernel (solution : Export.ExportedEnv) : IO Bool := do
  let env ← Lean.mkEmptyEnvironment
  -- Replaying Quot creates its other three constants in the kernel.
  let toReplay := (quotientTargets.extract 1 quotientTargets.size).foldl
    (init := solution.constMap) (·.erase ·)
  try
    let checked ← env.toKernelEnv.replay toReplay
    for name in quotientTargets do
      if let some original := solution.constMap[name]? then
        let some rebuilt := checked.find? name | return false
        if original != rebuilt then return false
    return true
  catch _ =>
    return false

private def verify (challengePath : System.FilePath) : IO UInt32 := do
  let challenge? ← try
    some <$> Export.parseStream (.ofHandle (← IO.FS.Handle.mk challengePath .read))
  catch _ => pure none
  let some challenge := challenge? | return 3
  unless (theoremTargets ++ definitionTargets).all (fun name => challenge.constMap.contains name) do return 3
  IO.println "challenge-ok"
  (← IO.getStdout).flush
  let solution? ← try some <$> Export.parseStream (← IO.getStdin) catch _ => pure none
  let some solution := solution? | return 10
  if let .error _ := Comparator.compareAt challenge solution (theoremTargets ++ legalAxioms)
      definitionTargets primitiveTargets then return 11
  if let .error _ := Comparator.checkAxioms solution theoremTargets definitionTargets legalAxioms then
    return 12
  if !(← acceptsKernel solution) then return 13
  return 0

def main : List String → IO UInt32
  | ["targets"] => do
    exportTargets.forM fun name => IO.println name
    return 0
  | ["verify", challengePath] => verify challengePath
  | _ => pure 2
