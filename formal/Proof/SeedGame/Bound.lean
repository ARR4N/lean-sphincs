module

public import Proof.SeedGame.Transfer
public import Proof.SeedGame.Wald

@[expose] public section

/-!
# Proof of seed: the bound

The advantage against the seed is at most `(h_top + w + 3) q / 2^256 ≤ 64 q / 2^256`, with `h_top ≤ 32`
the height of the top layer and `w ≤ 16` the length of a chain: `2 q / 2^256` for a query on the hidden
seed or on `SK.prf`, and `q (h_top + w + 1) / 2^(2 D)` for the other seeds, `D` being `digestBits`.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.SeedGame

variable [Params]

open Security Det Stop HiddenCost GraphView Reduce SeedModel Graph Assembly Eager Concrete
  Completeness _root_.leanSphincs.SeedGame.Tree Resample Collision Short Wald
  _root_.leanSphincs.SeedGame.Transfer

attribute [local instance] Classical.propDecidable

private theorem probEvent_bind_le_mul {α β γ : Type} (p : ProbComp α) (k : α → ProbComp β)
    (k' : α → ProbComp γ) (event : β → Prop) (event' : γ → Prop) (c : ℝ≥0∞)
    (h : ∀ a, Pr{let x ← k a}[event x] ≤ c * Pr{let x ← k' a}[event' x]) :
    Pr{let x ← p >>= k}[event x] ≤ c * Pr{let x ← p >>= k'}[event' x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (h a)

noncomputable local instance mainLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

theorem probEvent_seedFree_le (adversary : Adversary) (q : Nat) :
    Pr{let x ← leanSphincs.SeedGame.seedFreeExperiment adversary q}[Win x] ≤
      q * eps * (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps) := by
  have hreorder : leanSphincs.SeedGame.seedFreeExperiment adversary q =ᵈ (do
      let material ← sampleMaterial
      let answers ← $ᵗ CanonicalGraphLabels
      let rnd ← $ᵗ RTable
      let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
      let gs ← ($ᵗ Absorb.STab : ProbComp Absorb.STab)
      seedRun adversary gs q material answers table rnd) := by
    unfold leanSphincs.SeedGame.seedFreeExperiment
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Absorb.STab : ProbComp Absorb.STab) sampleMaterial
      _).trans (EvalDistEq.bind_right _ fun material => ?_)
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Absorb.STab : ProbComp Absorb.STab)
      ($ᵗ CanonicalGraphLabels) _).trans (EvalDistEq.bind_right _ fun answers => ?_)
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Absorb.STab : ProbComp Absorb.STab) ($ᵗ RTable)
      _).trans (EvalDistEq.bind_right _ fun rnd => ?_)
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hreorder.prEvent_eq]
  refine le_trans ?_ (mul_le_mul' le_rfl probEvent_root_le)
  refine probEvent_bind_le_mul _ _ _ _ _ _ fun material => ?_
  refine probEvent_bind_le_mul _ _ _ _ _ _ fun answers => ?_
  refine probEvent_bind_le _ _ _ _ fun rnd => ?_
  refine le_trans (probEvent_win_le adversary q material answers rnd) (le_of_eq ?_)
  congr 1
  have hmap : (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
      ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
        (pure (material, answers, table, v) :
          ProbComp (Material × CanonicalGraphLabels × Eager.Table × Outputs))) =
      (fun x : Eager.Table × Outputs => (material, answers, x.1, x.2)) <$>
        (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
          ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) := by
    simp [map_bind]
  rw [hmap, prEvent_map]

theorem seedAdvantage_le (adversary : Adversary) (q : Nat) (hbound : QueryBound adversary q) :
    advantage adversary ≤ ((maxLayerHeight + chainLength + 3 : ℕ) : ℝ≥0∞) * q / 2 ^ 256 := by
  have hinv : eps * eps ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    have hD : 256 ≤ digestBits + digestBits := by
      have h := output_le_two_digestBits
      unfold hashOutputBits at h
      omega
    rw [eps, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
    exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) hD
  have hmain : (q : ℝ≥0∞) * eps * (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps) ≤
      ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * q / 2 ^ 256 := by
    rw [div_eq_mul_inv]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hinv)
    ring
  refine le_trans (seedAdvantage_le_seedFree adversary q hbound)
    (le_trans (add_le_add (le_trans (probEvent_seedFree_le _ q) hmain) le_rfl) (le_of_eq ?_))
  simp only [div_eq_mul_inv]
  push_cast
  ring

theorem collisionCount_le :
    ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * (eps * eps) ≤ 62 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have hh := maxLayerHeight_le_32
  have hc := chainLength_le
  have hinv : eps * eps ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    have hD : 256 ≤ digestBits + digestBits := by
      have h := output_le_two_digestBits
      unfold hashOutputBits at h
      omega
    rw [eps, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
    exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) hD
  have hcount : ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) ≤ 62 := by
    exact_mod_cast (show maxLayerHeight + chainLength + 1 ≤ 62 by omega)
  exact mul_le_mul' hcount hinv

theorem seedAdvantage_le_64 (adversary : Adversary) (q : Nat) (hbound : QueryBound adversary q) :
    advantage adversary ≤ 64 * q / 2 ^ 256 := by
  have hmain : (q : ℝ≥0∞) * eps * (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps) ≤
      62 * q / 2 ^ 256 := by
    rw [div_eq_mul_inv]
    calc (q : ℝ≥0∞) * eps * (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps)
        = q * (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * (eps * eps)) := by ring
      _ ≤ q * (62 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := mul_le_mul' le_rfl collisionCount_le
      _ = 62 * q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by ring
  refine le_trans (seedAdvantage_le_seedFree adversary q hbound)
    (le_trans (add_le_add (le_trans (probEvent_seedFree_le _ q) hmain) le_rfl) (le_of_eq ?_))
  simp only [div_eq_mul_inv]
  ring

/-- `64 q / 2^256 = q / 2^250`. -/
theorem seedSecure_250 : SeedSecure 250 := fun q adversary hbound => by
  refine le_trans (seedAdvantage_le_64 adversary q hbound) ?_
  set x : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hsix : (64 : ℝ≥0∞) * x ^ 6 = 1 := by
    rw [show (64 : ℝ≥0∞) = 2 ^ 6 by norm_num, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  simp only [div_eq_mul_inv, ENNReal.inv_pow]
  calc 64 * (q : ℝ≥0∞) * x ^ 256 = q * (64 * x ^ 6) * x ^ 250 := by ring
    _ = q * x ^ 250 := by rw [hsix, mul_one]
    _ ≤ q * x ^ 250 := le_rfl

end leanSphincs.SeedGame
