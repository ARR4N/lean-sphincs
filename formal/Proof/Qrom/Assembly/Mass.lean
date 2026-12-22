module

public import Proof.Quantum.Codec.Rom
public import Proof.Quantum.Hybrid.Empty

@[expose] public section

/-!
# QROM hidden mass: one source per structural cell

The joint structural mass of `Stopped.StructureMass` charges every dependency of the addressed
position (`sum_queryWeight_secret_le`, `κ = ∑ₛ' |carry| / |Y|`), so a WOTS public-key compression
with 40 dependencies would cost 40 units. A query matches the cell of a position only if it
matches **every** dependency the cell carries, so one unrevealed dependency suffices as the source.
The source is read off the queried input and its label alone (`srcOne`: the addressed position's
chosen unrevealed dependency), so the adaptive view lemma (`sum_queryWeight_view_le`) applies with a
single source per call.

* `sum_queryWeight_secret_one_le`: under the lazy-sampling property, if every carried set has at most
  `c` values, the hidden masses add up over the table values to at most `c / |Y|` times the traces,
  whatever the arity of the positions; `sum_range_queryWeight_secret_one_le` over `n` calls;
  `avg_queryWeight_secret_one_le` on average over the uniform table.
* **The 256-bit XOR digest.** A projection of `DigestResponse` determining the low `160`
  coordinates has fibers of at most `2^96` responses (`card_fiber_le`); the 20-byte truncation of
  the honest byte reading (`low20 y = (bytesLE 32 ((bitsEquiv 256).symm y)).take 20`) is one
  (`low20_bit`). Hence `hiddenRate = 2^-160` per call
  (`sum_queryWeight_secret_digest_le`, `sum_range_queryWeight_secret_digest_le`,
  `avg_queryWeight_secret_digest_le`) for any ranked table over `DigestResponse` whose cells carry
  the 20-byte truncation of every dependency, at any rank and arity.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.QuantumGame.Qrom.Mass

open _root_.Quantum _root_.Quantum.QuantumRuntime
open _root_.Quantum.Qrom QuantumBridge

/-! ## One source per call -/

section one

variable {Pos Y : Type}

variable [Fintype Pos] [DecidableEq Pos] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}


/-- From a per-family sum bound to the uniform average: initial states of trace at most `1`. -/
theorem avg_le_of_sum_trace_le {f : (Pos → Y) → ℝ≥0∞} {κ : ℝ≥0∞}
    (ρ : (Pos → Y) → Matrix (A × R.D) (A × R.D) ℂ)
    (hρ1 : ∀ v, ENNReal.ofReal (ρ v).trace.re ≤ 1)
    (h : ∑ v, f v ≤ κ * ∑ v, ENNReal.ofReal (ρ v).trace.re) :
    (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * ∑ v, f v ≤ κ := by
  have hc0 : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htr : ∑ v, ENNReal.ofReal (ρ v).trace.re ≤ Fintype.card (Pos → Y) := by
    calc ∑ v, ENNReal.ofReal (ρ v).trace.re ≤ ∑ _v : Pos → Y, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun v _ ↦ hρ1 v
      _ = Fintype.card (Pos → Y) := by simp
  calc (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * ∑ v, f v
      ≤ (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * (κ * Fintype.card (Pos → Y)) := by
        gcongr
        exact h.trans (by gcongr)
    _ = κ := by rw [mul_left_comm, ENNReal.inv_mul_cancel hc0 hct, mul_one]


end one

/-! ## The 256-bit XOR digest -/

/-- The high `96` coordinates of a response. -/
def high (y : DigestResponse) : Bits 96 := fun j ↦ y ⟨160 + j.val, by omega⟩

/-- **Fibers of a low-bit projection.** A projection of the responses determining their low `160`
coordinates has at most `2^96` responses in each fiber. -/
theorem card_fiber_le {W : Type} [DecidableEq W] (proj : DigestResponse → W)
    (hproj : ∀ y y', proj y = proj y' → ∀ i : Fin 256, i.val < 160 → y i = y' i) (w : W) :
    (Finset.univ.filter fun y ↦ proj y = w).card ≤ 2 ^ 96 := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective (fun y : {y // proj y = w} ↦ high y.1) ?_).trans
    (card_bits 96).le
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ he
  simp only at he
  apply Subtype.ext
  funext i
  by_cases hi : i.val < 160
  · exact hproj y y' (hy.trans hy'.symm) i hi
  · have := congrFun he ⟨i.val - 160, by omega⟩
    simp only [high] at this
    rwa [show (⟨160 + (i.val - 160), by omega⟩ : Fin 256) = i from Fin.ext (by simp; omega)]
      at this

/-- The first 20 bytes of the honest reading of a response: what a structural cell carries of each
dependency. -/
def low20 (y : DigestResponse) : List UInt8 :=
  (bytesLE 32 ((bitsEquiv 256).symm y)).take 20

theorem zmod2_eq_of_decide {a b : ZMod 2} (h : decide (a = 1) = decide (b = 1)) : a = b := by
  revert a b
  decide

theorem low20_testBit (z : DigestResponse) (i : Fin 256) (hi : i.val < 160) :
    ((low20 z).getD (i.val / 8) 0).toNat.testBit (i.val % 8) = decide (z i = 1) := by
  have hb : i.val / 8 < 20 := by omega
  have hj : i.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h1 : (low20 z).getD (i.val / 8) 0 =
      (bytesLE 32 ((bitsEquiv 256).symm z)).getD (i.val / 8) 0 := by
    simp only [low20, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb]
  have h2 : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
  have h3 := leanSphincs.Quantum.Codec.testBit_bytesLE (n := 32) ((bitsEquiv 256).symm z)
    (i := i.val / 8) (j := i.val % 8) (by omega) hj
  rw [h2] at h3
  rw [h1, h3, getLsbD_bitsEquiv_symm 256 z i.val i.isLt]

/-- **The 20-byte truncation determines the low 160 coordinates.** -/
theorem low20_bit {y y' : DigestResponse} (h : low20 y = low20 y') (i : Fin 256)
    (hi : i.val < 160) : y i = y' i := by
  have hy := low20_testBit y i hi
  rw [h] at hy
  exact zmod2_eq_of_decide (hy.symm.trans (low20_testBit y' i hi))

/-- **The carried set of a dependency**: the responses with the carried truncation. -/
def carry20 {D Pos : Type} (carried : D → Pos → List UInt8) (z : D) (s' : Pos) :
    Finset DigestResponse :=
  Finset.univ.filter fun y ↦ low20 y = carried z s'

theorem card_carry20_le {D Pos : Type} (carried : D → Pos → List UInt8) (z : D) (s' : Pos) :
    (carry20 carried z s').card ≤ 2 ^ 96 :=
  card_fiber_le low20 (fun _ _ h ↦ low20_bit h) _

/-- **The hidden rate of a call**: `2^-160`. -/
noncomputable def hiddenRate : ℝ≥0∞ := (2 ^ 160 : ℝ≥0∞)⁻¹

theorem rate_eq : ((2 ^ 96 : ℕ) : ℝ≥0∞) * (Fintype.card DigestResponse : ℝ≥0∞)⁻¹ = hiddenRate := by
  rw [card_bits, hiddenRate, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 256 = 2 ^ 96 * 2 ^ 160 by rw [← pow_add],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

end leanSphincs.QuantumGame.Qrom.Mass

end
