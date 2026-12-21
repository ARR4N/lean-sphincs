module

public import Proof.Checkers.UnifiedFast2
public import Proof.Certificates.H30.B30.UData
public import Proof.Certificates.H30.B30.UDataPrecomp

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h30_b30_ok : checkPoisEnv 160 30 30 17 10 33981680 envExc_h30_b30 = true :=
  checkPoisEnv_of_fast p0_160_30_17_10_eq (by decide +kernel)
theorem envDelta_h30_b30_ok : checkPoisEnv 160 30 30 17 10 33981680 envDelta_h30_b30 = true :=
  checkPoisEnv_of_fast p0_160_30_17_10_eq (by decide +kernel)
theorem exactN6_h30_b30_ok : (match exactN6_h30_b30 with | none => true | some n6 => checkExactN6 160 30 30 17 10 33981680 envExc_h30_b30.kMax n6) = true := rfl
theorem cover_h30_b30_ok : checkIntervalsCover 730750818665451459101842416358141509827966271487 1 intervals_h30_b30 = true := by decide +kernel
theorem fastAux_h30_b30_ok : checkFastAux 160 30 30 17 10 envExc_h30_b30 envDelta_h30_b30 excTabs_h30_b30 nearTabs_h30_b30 p1Tabs_h30_b30 deltaCands_h30_b30 fastAux_h30_b30 = true :=
  checkFastAux_of_fast p0_160_30_17_10_eq (by decide +kernel)
theorem ivPrecomp_h30_b30_ok : checkIvPrecomp envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30 ivPrecomp_h30_b30 = true := by
  decide +kernel

end leanSphincs.Security.Unified
