module

public import Proof.Checkers.UnifiedFast2
public import Proof.Certificates.H30.B20.UDataPrecomp
public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataAux
public import Proof.Certificates.H30.B20.UDataIvs31

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem uivs_h30_b20_31_ok :
    checkIntervalsFast3 160 40 30 20 17 130687 p0_160_30_17_10
      envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20 ivPrecomp_h30_b20
      (intervals_h30_b20_155 ++ intervals_h30_b20_156 ++ intervals_h30_b20_157 ++ intervals_h30_b20_158 ++ intervals_h30_b20_159) = true := by
  decide +kernel

end leanSphincs.Security.Unified
