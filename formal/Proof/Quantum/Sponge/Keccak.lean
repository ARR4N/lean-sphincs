module

public import Proof.Quantum.Sponge.PermTail
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Proof.Quantum.Compat.Oracles

@[expose] public section

/-!
# The sponge bounds at Keccak-256 sizes

Keccak-256 is the sponge with rate `1088` bits, capacity `512` bits and output the first `256`
bits of the rate part. This file instantiates the generic bounds at these sizes, for any rate type
`X` with `|X| = 2^1088`, any capacity type `Z` with `|Z| = 2^512`, and any output map whose fibers
have at most `2^832` points.

* `prob_not_permGood_keccak`: with `s = 6`, a uniform permutation is `PermGood π 18` except with
  probability at most `2^-777`.
* `collisionRateBound_le_cube`, `preimageRateBound_le_cube`: the per-port fractions are at most
  `max (T F / |X|) (3 G (T + 1)^3 / |Z|)`, resp. `max (F / |X|) (3 G (T + 1)^3 / |Z|)`.
* `keccak_collision_weight_le`: for `T ≤ 2^k`, `k ≤ 123`, the collision event weight
  `6 T² ε` is at most `2^(3k) / 2^253`; `T ≤ 2^63` gives `2^-64`.
* `keccak_preimage_weight_le`: for `T ≤ 2^k`, `k ≤ 82`, the preimage event weight is at most
  `2^(2k) / 2^253`; `T ≤ 2^64` gives `2^-125`.
* `KeccakRate`, `KeccakCapacity`, `keccakOut`: concrete types, and the end-to-end event bounds
  `keccak256_eventWeight_collisionBad_le`, `keccak256_eventWeight_preimageBad_le`.
-/

namespace Quantum.Sponge

open Finset Quantum
open scoped ENNReal Kronecker

universe u v w

/-! ## Arithmetic helpers -/

theorem natCast_div_le_natCast_div {n m p q : ℕ} (hq : q ≠ 0) (h : n * q ≤ m * p) :
    (n : ℝ≥0∞) / m ≤ p / q := by
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hq))
    (Or.inl (ENNReal.natCast_ne_top q))]
  exact_mod_cast h

theorem natCast_mul_div_le_natCast_div {c n m p q : ℕ} (hq : q ≠ 0) (h : c * n * q ≤ m * p) :
    (c : ℝ≥0∞) * ((n : ℝ≥0∞) / m) ≤ p / q := by
  rw [← mul_div_assoc, ← Nat.cast_mul]
  exact natCast_div_le_natCast_div hq h

/-! ## The permutation is good -/

section PermGood

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

set_option exponentiation.threshold 4096 in
/-- At Keccak-256 sizes, a uniform permutation of `X × Z` fails `PermGood π 18` (`s = 6`) with
probability at most `2^-777`. -/
theorem prob_not_permGood_keccak (hX : Fintype.card X = 2 ^ 1088)
    (hZ : Fintype.card Z = 2 ^ 512) :
    (#(univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬PermGood π 18) : ℝ) /
        Fintype.card (Equiv.Perm (X × Z)) ≤ 1 / 2 ^ 777 := by
  have h := prob_not_permGood_le (X := X) (Z := Z) (s := 6) (by rw [hX, hZ]; norm_num)
  rw [hX, hZ] at h
  refine h.trans ?_
  have hc : (((2 ^ 512 : ℕ).choose 6 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 3072 / 720 :=
    (Nat.choose_le_pow_div (α := ℝ) 6 (2 ^ 512)).trans_eq
      (by rw [show Nat.factorial 6 = 720 from rfl]; push_cast; ring)
  set c : ℝ := (((2 ^ 512 : ℕ).choose 6 : ℕ) : ℝ)
  push_cast
  calc _ = c * ((2 : ℝ) ^ 1088) ^ 2 * ((2 ^ 512 / (2 ^ 1088 * 2 ^ 512)) ^ 6 +
          2 ^ 512 * (2 ^ 512 / (2 ^ 1088 * 2 ^ 512 - 2 * 6)) ^ 6) := by ring
    _ ≤ (2 : ℝ) ^ 3072 / 720 * ((2 : ℝ) ^ 1088) ^ 2 * ((2 ^ 512 / (2 ^ 1088 * 2 ^ 512)) ^ 6 +
          2 ^ 512 * (2 ^ 512 / (2 ^ 1088 * 2 ^ 512 - 2 * 6)) ^ 6) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
        norm_num
    _ ≤ 1 / 2 ^ 777 := by norm_num

end PermGood

/-! ## The per-port fractions -/

section Rates

variable {X Z : Type} [Fintype X] [Fintype Z]

theorem rateK_le (T G : ℕ) : (T + 1) * ((T + 1) * T + 2 * T) * G ≤ 3 * G * (T + 1) ^ 3 := by
  have : (T + 1) * ((T + 1) * T + 2 * T) ≤ 3 * (T + 1) ^ 3 := by
    nlinarith [Nat.zero_le (T * T * T), Nat.zero_le (T * T)]
  calc _ = G * ((T + 1) * ((T + 1) * T + 2 * T)) := by ring
    _ ≤ G * (3 * (T + 1) ^ 3) := by gcongr
    _ = _ := by ring

theorem rateK'_le {G : ℕ} (hG : 2 ≤ G) (T : ℕ) :
    (T + 1) + T * ((T + 1) * T + T + 1) * G + T * T * G + T ≤ 3 * G * (T + 1) ^ 3 := by
  nlinarith [Nat.zero_le (G * T * T * T), Nat.zero_le (G * T * T), Nat.mul_le_mul hG (le_refl T)]


/-! ## Event weights at Keccak-256 sizes -/

/-- The rate term: `6 T² (T 2^a) 2^b ≤ 2^n 2^(3k)` for `T ≤ 2^k` and `a + b + 3 = n`. -/
theorem rate_term_le {k T a b n : ℕ} (hT : T ≤ 2 ^ k) (hn : a + b + 3 = n) :
    6 * T ^ 2 * (T * 2 ^ a) * 2 ^ b ≤ 2 ^ n * 2 ^ (3 * k) := by
  subst hn
  calc 6 * T ^ 2 * (T * 2 ^ a) * 2 ^ b = 6 * T ^ 3 * (2 ^ a * 2 ^ b) := by ring
    _ ≤ 2 ^ 3 * (2 ^ k) ^ 3 * (2 ^ a * 2 ^ b) := by gcongr; norm_num
    _ = 2 ^ (a + b + 3) * 2 ^ (3 * k) := by rw [pow_add, pow_add, pow_mul']; ring

/-- The output term: `6 T² 2^a 2^b ≤ 2^n 2^(2k)` for `T ≤ 2^k` and `a + b + 3 = n`. -/
theorem output_term_le {k T a b n : ℕ} (hT : T ≤ 2 ^ k) (hn : a + b + 3 = n) :
    6 * T ^ 2 * 2 ^ a * 2 ^ b ≤ 2 ^ n * 2 ^ (2 * k) := by
  subst hn
  calc 6 * T ^ 2 * 2 ^ a * 2 ^ b ≤ 2 ^ 3 * (2 ^ k) ^ 2 * 2 ^ a * 2 ^ b := by gcongr; norm_num
    _ = 2 ^ (a + b + 3) * 2 ^ (2 * k) := by rw [pow_add, pow_add, pow_mul']; ring

/-- The capacity term with `G = 18`: `6 T² · 3 G (T+1)³ · 2^b ≤ 2^m 2^e` for `T ≤ 2^k` and
`5 k + 12 + b ≤ m + e`. -/
theorem capacity_term_le {k T b m e : ℕ} (hT : T ≤ 2 ^ k) (he : 5 * k + 12 + b ≤ m + e) :
    6 * T ^ 2 * (3 * 18 * (T + 1) ^ 3) * 2 ^ b ≤ 2 ^ m * 2 ^ e := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : T + 1 ≤ 2 * 2 ^ k := by linarith
  calc 6 * T ^ 2 * (3 * 18 * (T + 1) ^ 3) * 2 ^ b
      ≤ 6 * (2 ^ k) ^ 2 * (3 * 18 * (2 * 2 ^ k) ^ 3) * 2 ^ b := by gcongr
    _ = 2592 * (2 ^ k) ^ 5 * 2 ^ b := by ring
    _ ≤ 2 ^ 12 * (2 ^ k) ^ 5 * 2 ^ b := by gcongr; norm_num
    _ = 2 ^ (12 + k * 5 + b) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (m + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ m * 2 ^ e := pow_add _ _ _


end Rates

/-! ## Concrete Keccak-256 types -/

/-- The Keccak-256 output: the first 256 bits of the rate part. -/
def keccakOut (x : KeccakRate) : Fin 256 → ZMod 2 := fun i ↦ x (Fin.castAdd 832 i)

theorem card_keccakRate : Fintype.card KeccakRate = 2 ^ 1088 := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_keccakCapacity : Fintype.card KeccakCapacity = 2 ^ 512 := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Each output has `2^832` preimages: split the rate into its first 256 and last 832 bits. -/
theorem card_keccakOut_fiber (y : Fin 256 → ZMod 2) :
    #(univ.filter fun x : KeccakRate ↦ keccakOut x = y) = 2 ^ 832 := by
  calc #(univ.filter fun x : KeccakRate ↦ keccakOut x = y)
      = #(univ.filter fun p : (Fin 256 → ZMod 2) × (Fin 832 → ZMod 2) ↦ p.1 = y) :=
        card_equiv (Fin.appendEquiv (α := ZMod 2) 256 832).symm fun x ↦ by
          simp only [mem_filter, mem_univ, true_and]
          rfl
    _ = Fintype.card (Fin 832 → ZMod 2) := card_filter_fst_eq y
    _ = 2 ^ 832 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- At the concrete types, a uniform permutation fails `PermGood π 18` with probability at most
`2^-777`. -/
theorem keccak256_prob_not_permGood :
    (#(univ.filter fun π : Equiv.Perm (KeccakRate × KeccakCapacity) ↦ ¬PermGood π 18) : ℝ) /
        Fintype.card (Equiv.Perm (KeccakRate × KeccakCapacity)) ≤ 1 / 2 ^ 777 :=
  prob_not_permGood_keccak card_keccakRate card_keccakCapacity

end Quantum.Sponge

end
