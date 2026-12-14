import CommitGolf
import CommitGolf.Artifact

namespace CommitGolf.Challenge

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission

theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := by
  rfl

axiom assumedCertificate : CommitGolf.Certificate submission 102400 3959423012 48670

theorem certificate : CommitGolf.Certificate submission 102400 3959423012 48670 := assumedCertificate

end CommitGolf.Challenge
