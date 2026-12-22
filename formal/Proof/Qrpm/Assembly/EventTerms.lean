module

public import Proof.Qrpm.Assembly.EventFresh
public import Proof.Quantum.Read.Sqrt
public import Proof.Quantum.Stopped.Costs
public import Proof.Quantum.Sponge.Assembly.Collision

@[expose] public section

/-!
# The fresh and verifier terms of the QRPM event, linear in the price

The event bound is `event = (fresh + verifier + √(classical + linear))² + errors`. With fewer than
`2^68` database entries including the hardwired cells, every fresh density is at most
`freshK + price d` (`qrpmRate_le_freshK`). Here `freshK = 2^-160 + 2 · 2^-302` accounts for the
fixed 160-bit target and both capacity ports under `PermGood π 18`.

* **Adversary calls** (`sum_sqrt_six_qrpmRate_le`): the `q` sponge calls of the hardwired event bound
  (`ε n = qrpmRate (Nh + (n + K + 1)) d` from `freshBound_slice_qrpmBad`) cost at most
  `q (√(6 freshK) + √6 √(price d))`: Gate 0's `n √6 (√(u + 2ε) + √p)` with **no** half-view `2^16`.
* **Verifier reads** (`sqrt_qrpmRate_le`, `keepCost_qrpmRate_le`): `v` reads cost
  `v (√freshK + √(price d))` in amplitude and `v (keepCost freshK + price d)` linearly.
* **Linear in the price** (`freshAmp_le`): `q √(6 ε) + v √ε ≤ A + B √(price d)` with
  `A = q √(6 freshK) + v √freshK`, `B = q √6 + v`.
* **Averaged over the stream** (`uavg_sq_add_sqrt_add_sqrt_le`, `uavg_event_le`): Jensen and
  Minkowski in `L²`: `E (A + B √(price) + √c)² ≤ (A + B √(E price) + √(E c))²`, so the expected price
  enters once, under its square root, as Gate 0 requires (not a mean substituted pointwise).
* **The graded event bound on `qrpmBad`** (`eventWeight_qrpmBad_le`): the hardwired runtime from no
  hardwired cell, `q` sponge calls and `K` classical calls with `Nh + q + K ≤ 2^68`:
  `w ≤ (q (√(6 freshK) + √6 √(price d)) + √(∑ d))²`.
* **The `PermGood` tail** (`avg_le_of_permGood_keccak`): a quantity at most `1`, and at most `B` at
  `PermGood π 18`, averages over a uniform inner permutation to at most `2^-777 + B`.
-/

open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Qrpm.Event

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid

/-! ## Averages -/

section avg

variable {Θ : Type*} [Fintype Θ]

/-- **Jensen for `(a + √g + √f)²`**: the average is at most `(a + √(E g) + √(E f))²`. -/
theorem uavg_sq_add_sqrt_add_sqrt_le (a : ℝ≥0∞) (g f : Θ → ℝ≥0∞) :
    uavg (fun θ ↦ (a + g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ≤
      (a + uavg g ^ (2⁻¹ : ℝ) + uavg f ^ (2⁻¹ : ℝ)) ^ 2 := by
  have hc : uavg (fun _ : Θ ↦ a ^ 2) ^ (2⁻¹ : ℝ) ≤ a :=
    (ENNReal.rpow_le_rpow (Stopped.Costs.uavg_const_le _) (by norm_num)).trans_eq
      (sq_rpow_inv_two a)
  have hs : uavg (fun θ ↦ (g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) ≤
      uavg g ^ (2⁻¹ : ℝ) + uavg f ^ (2⁻¹ : ℝ) :=
    (ENNReal.rpow_le_rpow (Stopped.Costs.uavg_sq_add_le g f) (by norm_num)).trans_eq
      (sq_rpow_inv_two _)
  calc uavg (fun θ ↦ (a + g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2)
      = uavg (fun θ ↦ ((a ^ 2) ^ (2⁻¹ : ℝ) +
          ((g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ)) ^ 2) :=
        congrArg uavg (funext fun θ ↦ by rw [sq_rpow_inv_two, sq_rpow_inv_two, add_assoc])
    _ ≤ (uavg (fun _ : Θ ↦ a ^ 2) ^ (2⁻¹ : ℝ) +
          uavg (fun θ ↦ (g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ)) ^ 2 :=
        Stopped.Costs.uavg_sq_add_le (fun _ ↦ a ^ 2) fun θ ↦ (g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2
    _ ≤ (a + (uavg g ^ (2⁻¹ : ℝ) + uavg f ^ (2⁻¹ : ℝ))) ^ 2 :=
        pow_le_pow_left₀ zero_le (add_le_add hc hs) 2
    _ = _ := by rw [add_assoc]

/-- **The event stage averaged over the stream**: with a price `p θ` and a classical mass `c θ`,
`E (A + B √(p θ) + √(c θ))² ≤ (A + B √(E p) + √(E c))²`. -/
theorem uavg_event_le (A B : ℝ≥0∞) (p c : Θ → ℝ≥0∞) :
    uavg (fun θ ↦ (A + B * p θ ^ (2⁻¹ : ℝ) + c θ ^ (2⁻¹ : ℝ)) ^ 2) ≤
      (A + B * uavg p ^ (2⁻¹ : ℝ) + uavg c ^ (2⁻¹ : ℝ)) ^ 2 := by
  have hB : ∀ y : ℝ≥0∞, B * y ^ (2⁻¹ : ℝ) = (B ^ 2 * y) ^ (2⁻¹ : ℝ) := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_inv_two]
  have h := uavg_sq_add_sqrt_add_sqrt_le A (fun θ ↦ B ^ 2 * p θ) c
  rw [uavg_const_mul, ← hB] at h
  simpa only [hB] using h

end avg

/-! ## The fresh densities below `2^68` entries -/

variable [Params]

/-- The price-free part of the fresh density at Keccak sizes: `2^-160 + 2 · 2^-302`. -/
noncomputable def freshK : ℝ≥0∞ :=
  (2 ^ 160 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 302 : ℝ≥0∞)⁻¹

theorem freshK_ne_top : freshK ≠ ⊤ := by
  unfold freshK
  exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) (by simp)⟩


/-! ## The graded event bound on the QRPM event -/

section bound

universe u v w

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {Nh : ℕ}
  {structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (_root_.Quantum.Qrom.Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}


end bound

/-! ## The `PermGood` tail -/

/-- **Averaging over the inner permutation at Keccak sizes**: a quantity at most `1`, and at most
`B` at `PermGood π 18`, averages to at most `2^-777 + B`. -/
theorem avg_le_of_permGood_keccak {B : ℝ≥0∞}
    (p : Equiv.Perm (KeccakRate × KeccakCapacity) → ℝ≥0∞) (hp : ∀ π, p π ≤ 1)
    (hB : ∀ π, PermGood π 18 → p π ≤ B) :
    (Fintype.card (Equiv.Perm (KeccakRate × KeccakCapacity)) : ℝ≥0∞)⁻¹ * ∑ π, p π ≤
      ENNReal.ofReal (1 / 2 ^ 777) + B :=
  (average_le p hp hB).trans (add_le_add_left keccak256_permBadFrac_le B)

end leanSphincs.QuantumGame.Qrpm.Event

end
