module

public import Proof.Qrpm.Parallel.Tables.Boundary

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec

theorem slots_mul (m : Mode) (P q : ℕ) : slots m P * q = slots m (P*q) := by
  cases m
  · rfl
  · exact Nat.mul_assoc 2 P q

theorem slots_mono (m : Mode) {P P' : ℕ} (h : P ≤ P') : slots m P ≤ slots m P' := by
  cases m
  · exact h
  · exact Nat.mul_le_mul_left 2 h


/-- Work and depth suffice separately, also for widths beyond the listed last width. -/
theorem work_half (p : Profile) (m : Mode) (i : Fin 6) {P q : ℕ}
    (hq : q ≤ depth i) (hw : P*q ≤ work p m i) : curve p (slots m P) q ≤ 2⁻¹ := by
  have h : slots m P * q ≤ slots m (lastWidth p m i) * depth i := by
    rw [slots_mul, slots_mul]
    exact slots_mono m hw
  exact min_le_of_right_le ((raw_mono p h hq).trans (width_boundary p m i).1)

theorem depth40_half_direct (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P*q ≤ if p = .standard then 2^109 else 2^108) :
    curve p P q ≤ 2⁻¹ :=
  work_half p .direct 2 hq (hw.trans (by cases p <;> decide +kernel))

theorem depth40_half_coherent (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P*q ≤ if p = .standard then 2^108 else 2^107) :
    curve p (2*P) q ≤ 2⁻¹ :=
  work_half p .coherent 2 hq (hw.trans (by cases p <;> decide +kernel))

/-! ### The supplemental row at depth `depth72` -/


theorem work_half72 (p : Profile) (m : Mode) {P q : ℕ}
    (hq : q ≤ depth72) (hw : P*q ≤ work72 p m) : curve p (slots m P) q ≤ 2⁻¹ := by
  have h : slots m P * q ≤ slots m (lastWidth72 p m) * depth72 := by
    rw [slots_mul, slots_mul]
    exact slots_mono m hw
  exact min_le_of_right_le ((raw_mono p h hq).trans (width_boundary72 p m).1)

end leanSphincs.QuantumGame.Parallel.Qrpm
