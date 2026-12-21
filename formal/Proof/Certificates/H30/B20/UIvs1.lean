module

public import Proof.Checkers.UnifiedFast2
public import Proof.Certificates.H30.B20.UDataPrecomp
public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataAux
public import Proof.Certificates.H30.B20.UDataIvs1

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem uivs_h30_b20_1_ok :
    checkIntervalsFast3 160 40 30 20 17 130687 p0_160_30_17_10
      envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20 ivPrecomp_h30_b20
      (intervals_h30_b20_5 ++ intervals_h30_b20_6 ++ intervals_h30_b20_7 ++ intervals_h30_b20_8 ++ intervals_h30_b20_9) = true := by
  decide +kernel

end leanSphincs.Security.Unified
