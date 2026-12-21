module

public import Proof.Checkers.UnifiedFast
public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataEnvFast
public import Proof.Certificates.H30.B30.UDataCands1

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem deltaCands_h30_b30_18_ok : deltaCands_h30_b30_18.all (checkDeltaCand 160 30 30 17 10 envDelta_h30_b30) = true :=
  deltaCands_of_fast6 (by decide) (by decide) p0_160_30_17_10_eq envFastDelta_h30_b30_eq (by decide +kernel)

end leanSphincs.Security.Unified
