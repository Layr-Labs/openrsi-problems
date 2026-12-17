/-
Copyright (c) 2026 OpenRSI contributors.
Released under the Apache 2.0 license in LICENSE.
-/
import Lean

namespace CommitGolfVerifier

open Lean

def submissionTarget : Name := `CommitGolf.Challenge.submission
def matchesArtifactTarget : Name := `CommitGolf.Challenge.submission_matches_artifact
def certificateTarget : Name := `CommitGolf.Challenge.certificate

def theoremTargets : Array Name := #[certificateTarget, matchesArtifactTarget]
def definitionTargets : Array Name := #[submissionTarget]
def legalAxioms : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

def exitOk : UInt32 := 0
def exitBuildFailed : UInt32 := 1
def exitBadArgs : UInt32 := 2
def exitBadChallenge : UInt32 := 3
def exitExportMalformed : UInt32 := 10
def exitStatementMismatch : UInt32 := 11
def exitAxiomNotPermitted : UInt32 := 12
def exitKernelRejected : UInt32 := 13

end CommitGolfVerifier
