module

public import Proof.Qrpm.Assembly.ShadowGentle
public import Proof.Qrpm.Assembly.ShadowResidualPlain
public import Proof.Qrpm.Assembly.FixedSplitBound
public import Proof.Qrpm.Assembly.ShadowWorld
public import Proof.Qrpm.Assembly.GraphSurrogate

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge FixedSplit
  Security _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports) {q : ℕ}


def ApartBoundary : Prop :=
  letI := p.params
  ¬GraphSurrogate.SurrogateHit (material p P T)
    (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y

def Usable (t : SpongeKeys X Z) : Prop :=
  Prepared π p P T y f t ∧ ApartBoundary p P T y

theorem apartBoundary_failure :
    avg (fun y ↦ flag (¬ApartBoundary p P T y)) ≤ (2^140 : ℝ≥0∞)⁻¹ := by
  simp only [ApartBoundary, not_not]
  cases p with
  | standard =>
    let _ := Profile.standard.params
    exact (GraphSurrogate.avg_surrogateHit_standard P T).trans (by ennreal_num)
  | automated =>
    let _ := Profile.automated.params
    exact (GraphSurrogate.avg_surrogateHit_automated P T).le.trans zero_le

noncomputable def exceptional : ℝ≥0∞ :=
  avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
    flag (¬Usable π p P T y f (h,k,k'))) + 2^55 * (limit p * ((2 : ℝ≥0∞)^160)⁻¹)


theorem avg_exceptional :
    (avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦ exceptional π p w.1 w.2 y f) ≤
      ((2 : ℝ≥0∞)^61)⁻¹ := by
  simp only [exceptional, avg_add, avg_const]
  refine (add_le_add ?_ le_rfl).trans (b :=
    ((2 : ℝ≥0∞)^62)⁻¹ + (2^140)⁻¹ + 2^55 * (limit p * (2^160 : ℝ≥0∞)⁻¹)) ?_
  · have he (π : Equiv.Perm (X × Z)) (P : Word) (T : Table) (y : @Round p.params → X)
        (f : JointKey) (k k' : X → Z) (h : Z → X) :
        flag (¬Usable π p P T y f (h,k,k')) ≤
        flag (¬Prepared π p P T y f (h,k,k')) + flag (¬ApartBoundary p P T y) := by
      exact (flag_mono fun hn ↦ not_and_or.mp hn).trans (flag_or_le _ _)
    let _ := p.params
    refine (avg_mono fun (w : Word × Table) ↦ avg_mono fun (π : Equiv.Perm (X × Z)) ↦
      avg_mono fun (y : Round → X) ↦ avg_mono fun (f : JointKey) ↦ avg_mono fun (k : X → Z) ↦
      avg_mono fun (k' : X → Z) ↦ avg_mono fun (h : Z → X) ↦ he π w.1 w.2 y f k k' h).trans ?_
    simp only [avg_add, avg_const]
    exact add_le_add (prepared_bad p) (avg_le fun w ↦ apartBoundary_failure p w.1 w.2)
  have h : (limit p : ℝ≥0∞) ≤ 2^20 := by
    exact_mod_cast (show limit p ≤ 2^20 by cases p <;> simp [limit])
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' h le_rfl))).trans ?_
  ennreal_num


end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
