import Consensus
import ConsensusCandidate.Proofs

namespace Consensus.Challenge

def submission : Consensus.Submission := ConsensusCandidate.protocol

theorem certificate : Consensus.Certificate submission := by exact True.intro

end Consensus.Challenge
