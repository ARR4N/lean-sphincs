module

public import Proof.Checkers.UnifiedFast
public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataEnvFast
public import Proof.Certificates.H30.B20.UDataNear

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nearTabs_h30_b20_1_ok : nearTabs_h30_b20_1.all (checkHingeTable 160 30 20 17 10 0 false envExc_h30_b20) = true :=
  hingeTables_one_of_fast6 (by decide) (by decide) p0_160_30_17_10_eq envFastExc_h30_b20_eq rfl (by decide +kernel)

end leanSphincs.Security.Unified
