module

public import Proof.Qrpm.Multi.Arithmetic
public import Proof.Quantum.Multi.Tiers

@[expose] public section

/-!
# The polynomial envelope with a separate signing budget

With the signing requests across all users capped at `2^40 * p.limit`, separately from the depth
`q`, the coherent layers give an amplitude on the `q √P / 2^80` scale. The resulting squared
coefficient is rounded only once, up to the next integer.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

private theorem coeffAt_le_tier (p : Profile) {d : ℝ≥0∞} (hd : d ≤ tierPrice p 3) :
    coeffAt d * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤
      (17 + (2^25)⁻¹ + 6 * ((if p = .standard then 1883716328813206 else 563321697999909 : ℕ) : ℝ≥0∞) / 10^12) *
        (1414213562374 / 10^12) := by
  have hs : (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 1414213562374 / 10^12 :=
    root_le_of_le_sq (by ennreal_num)
  let r : Profile → ℕ := fun p ↦ if p = .standard then 1883716328813206 else 563321697999909
  have hr : (6 * (1 + 2^160 * tierPrice p 3 + (2^8)⁻¹)) ^ (2⁻¹ : ℝ) ≤ (r p : ℝ≥0∞) / 10^12 := by
    apply root_le_of_le_sq
    cases p
    · rw [show tierPrice .standard 3 = (564 : ℝ≥0∞) / (1000 * 2^140) from rfl,
        show r .standard = 1883716328813206 from rfl]
      ennreal_num
    · rw [show tierPrice .automated 3 = (807 : ℝ≥0∞) / (1000 * 2^144) from rfl,
        show r .automated = 563321697999909 from rfl]
      ennreal_num
  have hc : coeffAt d ≤ 17 + (2^25)⁻¹ + 6 * ((r p : ℝ≥0∞) / 10^12) :=
    (coeffAt_mono hd).trans (add_le_add le_rfl (mul_le_mul' le_rfl hr))
  rw [mul_div_assoc]
  exact mul_le_mul' hc hs

/-- Integer ceiling of `3 (√2 a(d))²` at the largest tier, when `B ≤ n * p.limit` so `extraFee = 0`. -/
def separateCoeff : Profile → ℕ
  | .standard => 768_759_040
  | .automated => 69_234_809

private theorem separate_coeff_le (p : Profile) {d : ℝ≥0∞} (hd : d ≤ tierPrice p 3) :
    3 * (coeffAt d * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ))^2 ≤ separateCoeff p := by
  calc _ ≤ 3 * ((17 + (2^25)⁻¹ + 6 * ((if p = .standard then 1883716328813206 else 563321697999909 : ℕ) : ℝ≥0∞) / 10^12) *
        (1414213562374 / 10^12))^2 :=
        mul_le_mul' le_rfl (pow_le_pow_left' (coeffAt_le_tier p hd) 2)
    _ ≤ _ := by
      cases p <;> simp only [separateCoeff, reduceCtorEq, ↓reduceIte] <;> ennreal_num

/-- The polynomial envelope when total signing requests are capped separately at `2^40 * p.limit`. -/
noncomputable def separateBound (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((separateCoeff p * P * q^2 + 155526 * P * q * limit p : ℕ) : ℝ≥0∞) / 2^160 + 1 / 2^12

/-- Crossing the physical-work ceiling makes the separate-budget polynomial trivial for every width. -/
theorem separate_one (p : Profile) {P q : ℕ} (hw : 2 * P * q > 2^151) :
    1 ≤ separateBound p P q := by
  have hc : 2^26 ≤ separateCoeff p := by cases p <;> decide
  have hq : 1 ≤ q := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hw
  have hpq : 2^150 ≤ P * q := by rw [Nat.mul_assoc] at hw; omega
  have hu : 2^160 ≤ separateCoeff p * P * q^2 := by
    calc (2 : ℕ)^160 = 2^10 * 2^150 * 1 := by norm_num
      _ ≤ separateCoeff p * (P * q) * q := Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) hpq) hq
      _ = _ := by ring
  unfold separateBound
  refine le_trans ?_ le_self_add
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  exact_mod_cast hu.trans (Nat.le_add_right _ _)

/-- The unexpanded estimate for `B ≤ 2^40 * p.limit` (`extraFee = 0`), valid for every width `P`. -/
theorem separate_poly (p : Profile) {P q : ℕ} {d : ℝ≥0∞} (hd : d ≤ tierPrice p 3) :
    ampAt p (2^40) (2*P) q d ^ 2 ≤ separateBound p P q := by
  let r := (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  let a := coeffAt d * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  have h : ampAt p (2^40) (2*P) q d = a * q * r / 2^80 +
      161 * (((2 * P * q * limit p : ℕ) : ℝ≥0∞) * (2^160)⁻¹) ^ (2⁻¹ : ℝ) +
      ((2^40 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2^27)⁻¹ := by
    unfold ampAt a r
    rw [Nat.cast_mul 2 P, Nat.cast_ofNat, root_mul 2 (P : ℝ≥0∞)]
    simp only [div_eq_mul_inv]
    ring
  rw [h]
  refine (Multi.Tables.sq_add_three_le ..).trans ?_
  unfold separateBound
  rw [Nat.cast_add, ENNReal.add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, show r^2 = P from Grades.sq_rpow_inv_two _,
      ← ENNReal.inv_pow, ← pow_mul, show 80 * 2 = 160 from rfl]
    calc _ = 3 * a^2 * (P * (q : ℝ≥0∞)^2 * (2^160)⁻¹) := by ring
      _ ≤ separateCoeff p * (P * (q : ℝ≥0∞)^2 * (2^160)⁻¹) :=
        mul_le_mul' (separate_coeff_le p hd) le_rfl
      _ = _ := by push_cast; simp only [div_eq_mul_inv]; ring
  · rw [mul_pow, Grades.sq_rpow_inv_two]
    push_cast
    simp only [div_eq_mul_inv]
    exact le_of_eq (by ring)
  · rw [mul_pow, Grades.sq_rpow_inv_two]
    ennreal_num

end leanSphincs.QuantumGame.Multi.Qrpm
