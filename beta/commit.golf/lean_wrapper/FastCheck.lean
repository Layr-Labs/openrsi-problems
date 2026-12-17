/-
Copyright (c) 2026 OpenRSI contributors.
Released under the Apache 2.0 license in LICENSE.
-/
import Lean
import Targets

open Lean CommitGolfVerifier

private def checkEnv (env : Environment) (proofBytes commitCycles openingCycles : Nat) : IO UInt32 := do
  let some subInfo := env.find? submissionTarget | do
    IO.eprintln s!"missing {submissionTarget}"
    return exitStatementMismatch
  let some matchInfo := env.find? matchesArtifactTarget | do
    IO.eprintln s!"missing {matchesArtifactTarget}"
    return exitStatementMismatch
  let some certInfo := env.find? certificateTarget | do
    IO.eprintln s!"missing {certificateTarget}"
    return exitStatementMismatch

  let ctx : Core.Context := { fileName := "<fastcheck>", fileMap := default }
  let state : Core.State := { env := env }
  let (code, _) ← (do
    let typeOk ← Meta.MetaM.run' do
      Meta.withTransparency .reducible do
        let subExpected := Expr.const `CommitGolf.Submission []
        if !(← Meta.isDefEq subInfo.type subExpected) then
          return false
        let matchExpected ← Meta.mkEq
          (Expr.const submissionTarget [])
          (Expr.const `CommitGolf.Artifact.submission [])
        if !(← Meta.isDefEq matchInfo.type matchExpected) then
          return false
        let certExpected := mkAppN (Expr.const `CommitGolf.Certificate []) #[
          Expr.const submissionTarget [],
          mkNatLit proofBytes,
          mkNatLit commitCycles,
          mkNatLit openingCycles
        ]
        if !(← Meta.isDefEq certInfo.type certExpected) then
          return false
        return true
    if !typeOk then
      IO.eprintln "statement type mismatch against trusted CommitGolf.Challenge bounds"
      return exitStatementMismatch

    let mut seen : Array Name := #[]
    for decl in theoremTargets do
      let axioms ← Lean.collectAxioms decl
      for ax in axioms do
        if !legalAxioms.contains ax then
          IO.eprintln s!"disallowed axiom in {decl}: {ax}"
          return exitAxiomNotPermitted
        if !seen.contains ax then
          seen := seen.push ax

    IO.println ("fastcheck-ok " ++ String.intercalate "," (seen.toList.map toString))
    return exitOk
  ).toIO ctx state
  return code

unsafe def main : List String → IO UInt32
  | [solutionPath, oleanPath, proofStr, commitStr, openingStr] => do
    let some proofBytes := proofStr.toNat? | return exitBadArgs
    let some commitCycles := commitStr.toNat? | return exitBadArgs
    let some openingCycles := openingStr.toNat? | return exitBadArgs
    Lean.initSearchPath (← Lean.findSysroot)
    Lean.enableInitializersExecution
    let input ← IO.FS.readFile solutionPath
    let opts := Options.empty.setBool `autoImplicit false
    let env? ← Lean.Elab.runFrontend input opts solutionPath `Solution
      (oleanFileName? := some oleanPath)
    let some env := env? | return exitBuildFailed
    checkEnv env proofBytes commitCycles openingCycles
  | _ => do
    IO.eprintln "usage: commit-golf-fastcheck <Solution.lean> <Solution.olean> <proofBytes> <commitCycles> <openingCycles>"
    return exitBadArgs
