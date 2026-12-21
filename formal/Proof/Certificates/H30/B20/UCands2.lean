module

public import Proof.Checkers.UnifiedFast
public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataEnvFast
public import Proof.Certificates.H30.B20.UDataCands0

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem deltaCands_h30_b20_2_ok : deltaCands_h30_b20_2.all (checkDeltaCand 160 30 20 17 10 envDelta_h30_b20) = true :=
  deltaCands_of_fast6 (by decide) (by decide) p0_160_30_17_10_eq envFastDelta_h30_b20_eq (by decide +kernel)

end leanSphincs.Security.Unified
