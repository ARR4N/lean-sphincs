module

public import Proof.Checkers.UnifiedFast
public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataEnvFast
public import Proof.Certificates.H30.B30.UDataExc16

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b30_67_ok : excTabs_h30_b30_67.all (checkHingeTable 160 30 30 17 10 0 false envExc_h30_b30) = true :=
  hingeTables_one_of_fast6 (by decide) (by decide) p0_160_30_17_10_eq envFastExc_h30_b30_eq rfl (by decide +kernel)

end leanSphincs.Security.Unified
