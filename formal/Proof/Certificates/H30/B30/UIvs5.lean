module

public import Proof.Checkers.UnifiedFast2
public import Proof.Certificates.H30.B30.UDataPrecomp
public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataAux
public import Proof.Certificates.H30.B30.UDataIvs5

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem uivs_h30_b30_5_ok :
    checkIntervalsFast3 160 40 30 30 17 33981680 p0_160_30_17_10
      envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30 ivPrecomp_h30_b30
      (intervals_h30_b30_25 ++ intervals_h30_b30_26 ++ intervals_h30_b30_27 ++ intervals_h30_b30_28 ++ intervals_h30_b30_29) = true := by
  decide +kernel

end leanSphincs.Security.Unified
