module

public import Proof.Quantum.Games.Encoding
public import Proof.Qrom.Bytes
public import Proof.Quantum.Games.Compare
public import Proof.Quantum.Windows.Landing

@[expose] public section

/-! # Lazy tables of the private SHAKE and PRF material

At a seed `s`, the SHAKE material is read at the cell of `keyInput p s` (position `none`) and at
the cells of `slotInput P s i` (position `some i`), where `P` is decoded from the value at
`none`. At a key `k`, the PRF is read at the cells of `prfInput P k m`. Overwriting a uniform
table at these cells by uniform values gives a uniform table (`avg_fillX`, `avg_fillH`). Every
cell carries its seed (bytes `42..74`), respectively its key (bytes `0..32`), so for a fixed
query only one seed, respectively key, can make the overwritten table answer differently
(`avg_changed_fillX`, `avg_changed_fillH`). -/

namespace leanSphincs.QuantumGame.Qrom

open Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Qrom
open scoped ENNReal

/-! ## Generic facts -/


/-- A property holding at no more than one point has probability at most `1 / |S|`. -/
theorem avg_flag_le_inv_card {S : Type} [Fintype S] (P : S → Prop)
    (h : ∀ s s', P s → P s' → s = s') :
    avg (fun s ↦ flag (P s)) ≤ (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have hsum : ∑ s, flag (P s) ≤ 1 := by
    by_cases hex : ∃ s₀, P s₀
    · obtain ⟨s₀, hs₀⟩ := hex
      rw [Finset.sum_eq_single s₀ (fun b _ hb ↦ flag_false fun hP ↦ hb (h b s₀ hP hs₀))
        (fun hn ↦ absurd (Finset.mem_univ _) hn), flag_true hs₀]
    · rw [Finset.sum_eq_zero fun s _ ↦ flag_false fun hs ↦ hex ⟨s, hs⟩]
      exact zero_le
  calc avg (fun s ↦ flag (P s)) ≤ (Fintype.card S : ℝ≥0∞)⁻¹ * 1 :=
        mul_le_mul_right hsum _
    _ = _ := mul_one _

theorem card_seed : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 256 := by
  rw [_root_.leanSphincs.Quantum.Windows.card_vector_uInt8, Nat.cast_pow,
    show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-- A basis query answered differently by two tables reads a point where they differ. -/
theorem ne_of_oracleEquiv_ne {D Y : Type} [AddCommGroup Y] {G G' : D → Y} (x : D × Y)
    (h : oracleEquiv G x ≠ oracleEquiv G' x) : G' x.1 ≠ G x.1 := fun e ↦
  h (by rw [oracleEquiv_apply, oracleEquiv_apply, e])

/-- Inputs of length `n ≤ 842` from which `f` reads `s`, with address `z`. -/
def Carries (f : Bytes → Bytes) (n : ℕ) (s : Seed) (z : Address) : Prop :=
  ∃ l : Bytes, l.length = n ∧ f l = s.toList ∧ address l = z

theorem Carries.unique {f : Bytes → Bytes} {n : ℕ} (hn : n ≤ 842) {s s' : Seed} {z : Address}
    (h : Carries f n s z) (h' : Carries f n s' z) : s = s' := by
  obtain ⟨l, hl, hs, rfl⟩ := h
  obtain ⟨l', hl', hs', he⟩ := h'
  obtain rfl := address_inj (hl' ▸ hn) (hl ▸ hn) he
  exact Vector.toList_inj.mp (hs.symm.trans hs')

/-! ## Inputs -/

theorem keyInput_window (p : Profile) (s : Seed) :
    ((keyInput p s).drop 20).take 22 = adrs 0 0 KEYS := by
  unfold keyInput
  rw [List.append_assoc, List.drop_left' (by simp [TAG_length, be]),
    List.take_left' (adrs_length ..)]

theorem slotInput_window (P : Word) (s : Seed) (i : Slot) :
    ((slotInput P s i).drop 20).take 22 = i.val.toList := by
  rw [slotInput, List.append_assoc, List.drop_left' (Vector.length_toList ..),
    List.take_left' (Vector.length_toList ..)]

theorem keyInput_seed (p : Profile) (s : Seed) : (keyInput p s).drop 42 = s.toList := by
  rw [keyInput, List.drop_left' (by simp [TAG_length, be, adrs_length])]

theorem slotInput_seed (P : Word) (s : Seed) (i : Slot) : (slotInput P s i).drop 42 = s.toList := by
  rw [slotInput, List.drop_left' (by simp)]

theorem prfInput_key (P : Word) (k : Seed) (m : Req) : (prfInput P k m).take 32 = k.toList := by
  rw [prfInput, List.append_assoc, List.append_assoc, List.take_left' (Vector.length_toList ..)]

theorem prfInput_req (P : Word) (k : Seed) (m : Req) : (prfInput P k m).drop 72 = m.toList := by
  rw [prfInput, List.drop_left' (by simp [FRAME_length])]

/-- The SHAKE inputs at a seed: the key cell and the slot cells under the public seed `P`. -/
def shakeInput (p : Profile) (s : Seed) (P : Word) : Option Slot → Bytes
  | none => keyInput p s
  | some i => slotInput P s i

theorem length_shakeInput (p : Profile) (s : Seed) (P : Word) :
    ∀ o, (shakeInput p s P o).length = 74
  | none => length_keyInput p s
  | some i => length_slotInput P s i

theorem shakeInput_seed (p : Profile) (s : Seed) (P : Word) :
    ∀ o, (shakeInput p s P o).drop 42 = s.toList
  | none => keyInput_seed p s
  | some i => slotInput_seed P s i

/-- The key cell does not read `P`. -/
theorem shakeInput_none (p : Profile) (s : Seed) (P P' : Word) :
    shakeInput p s P none = shakeInput p s P' none := rfl

theorem shakeInput_injective (p : Profile) (s : Seed) (P : Word) :
    Function.Injective (shakeInput p s P) := by
  have w : ∀ o, ((shakeInput p s P o).drop 20).take 22 = o.elim (adrs 0 0 KEYS) (·.val.toList)
    | none => keyInput_window p s
    | some i => slotInput_window P s i
  intro o o' h
  have e := (w o).symm.trans ((congrArg (fun l ↦ (l.drop 20).take 22) h).trans (w o'))
  rcases o with _ | i <;> rcases o' with _ | j
  · rfl
  · exact absurd e.symm j.property
  · exact absurd e i.property
  · exact congrArg some (Subtype.ext (Vector.toList_inj.mp e))

/-! ## SHAKE -/


/-! ## PRF -/


end leanSphincs.QuantumGame.Qrom
