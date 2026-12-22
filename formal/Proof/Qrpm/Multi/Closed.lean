module

public import Proof.Qrpm.Multi.Polynomial
public import Proof.Qrpm.Multi.Ledger

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec
open scoped ENNReal

/-- The tighter separate-budget polynomial bounds `curve` for every width `P`, depth `q`, and
signing cap `B` (used with `Multi.Qrpm.secure` for `B ≤ 2^40 * p.limit`, where `extraFee = 0`). -/
theorem separate_closed (p : Profile) {P q B : ℕ} :
    curve p (2^40) B (2*P) q ≤ separateBound p P q := by
  by_cases hw : 2 * P * q ≤ 2^151
  · have hd := certPrice_le_tierPrice p 3 le_rfl B
    refine min_le_of_right_le ?_
    rw [raw]
    exact (rawAt_le_sq p B (certPrice p (2^40) B) le_rfl hw).trans (separate_poly p hd)
  · exact (min_le_left _ _).trans (separate_one p (by omega))

end leanSphincs.QuantumGame.Multi.Qrpm
