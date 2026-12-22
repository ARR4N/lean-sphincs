module

public import Proof.Qrpm.Assembly.SingleWiring
public import Proof.Qrpm.Assembly.MassHybrid
public import Proof.Qrpm.Assembly.PrunedGame

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open IPFunctor Paths Core GraphCost GraphLabels Load Spec Private Stopped StaticWave QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (m : M) (b : Adversary Ports)

noncomputable def restricted (w : @World p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtime1R X Z (layer π p P w) (∅, m)).evalDist₂ .instruments
    (realizeT w (programmed π p P R us uv b)) (SubState.basis ()) Pruning.Won

noncomputable def bare (w : @World p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtimeR (∅, m)).evalDist₂ .instruments (realizeT w (programmed π p P R us uv b))
    (SubState.basis ()) Pruning.Won

/-- Pay only for a collision of one-payload labels in the two downstream masks. -/
theorem lift_restricted (w : @World p.params) :
    letI := p.params
    programmedWin π p P (table w) R us uv b (ys w) (fs w) m ≤
      restricted π p P R us uv m b w + flag (¬enabled π p P w) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  by_cases h : enabled π p P w
  · unfold programmedWin restricted layer
    rw [assign_world, ite_eq_left h]
    exact le_self_add
  · rw [flag_true h]
    refine le_trans ?_ le_add_self
    exact (MeasureTheory.measure_mono (Set.subset_univ Pruning.Won)).trans
      (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

instance nonemptyVal [Params] : ∀ i : Paths.Slot, Nonempty (Val i)
  | .inl _ => ⟨(0 : X)⟩
  | .inr _ => ⟨(0 : Z)⟩

noncomputable def hiddenAmp (q : ℕ) :=
  Mass.hybTermS q ((2 : ℝ≥0∞)^160)⁻¹ (graphReads p * ((2 : ℝ≥0∞)^160)⁻¹)


theorem disabled_le : avg (fun π : Equiv.Perm (X × Z) ↦ avg fun w : @World p.params ↦
    flag (¬enabled π p P w)) ≤ ((2 : ℝ≥0∞)^68)⁻¹ := by
  let _ := p.params
  rw [avg_comm]
  exact avg_le fun w ↦ unique_bad p (param p P) (fs w)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
