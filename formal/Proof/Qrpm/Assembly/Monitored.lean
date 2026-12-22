module

public import Proof.Qrpm.Assembly.ProgrammedCost

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core Load Spec Private Stopped StaticWave QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge Compare
open scoped ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m : M) {q : ℕ}

/-- Monitors operate at each of the signing and verifying calls. Both masks are on
actual paths, not on an independently sampled root or transformed permutation. -/
noncomputable def monitored (b : Adversary Ports) : ℝ≥0∞ :=
  letI := p.params
  avg fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
    flag (¬ publicHit p w y) * avg fun f : JointKey ↦
      flag (Function.Injective (capAt (material p w.1 w.2) π y f)) *
        avg fun R : Bases ↦ programmedWin π p w.1 w.2 R us uv b y f m

theorem frozen_le_monitored (b : Adversary Ports) :
    avg (frozenWin p b) ≤ monitored p us uv m b + publicLoss p := by
  refine (avg_mono (frozenWin_le_clean p b)).trans ?_
  rw [avg_add, avg_const]
  exact add_le_add (avg_mono (cleanWin_le_programmed p us uv b m)) le_rfl


end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
