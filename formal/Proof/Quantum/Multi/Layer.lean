module

public import Proof.Quantum.Multi.Reserve
public import Proof.Quantum.Parallel.Fresh

@[expose] public section

/-!
# The forecast-averaged frozen-target layer

One direct layer of width `N` on the hardwired sponge runtime with a record memory of arbitrary
type (for `n` users, tagged coordinates and a vector of selector memories) is one conjugation of
the joint register (`Parallel.layer_matrix`). For each completed disclosure the target of the bank
event is frozen during the whole layer, so the arbitrary-PSD estimate applies per completion; the
estimates mix under the common completion (`tapeBank_layer`).

* `tape_layer`: from a per-target estimate of the joint conjugation to the averaged bank.
* `tape_layer_cellTarget`: for cell-target events (`CellTargetBad`) with fresh bound `ε e` of
  every slice, `√bank(layer ρ) ≤ √bank ρ + √N √(𝔼[6 ε] wt ρ)` with no other hypothesis: no
  distinctness of addresses, no separation of users and no pair term.
-/

namespace leanSphincs.QuantumGame.Multi

open StaticWave.Cut _root_.Quantum _root_.Quantum.Parallel _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Qrom _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

private theorem potential_relabel {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] (K : Matrix D D ℂ)
    (e : A ≃ B) (ρ : SubState (A × D)) :
    potential K (((SubInstrument.relabel e).frame D).post ρ ()).matrix ≤ potential K ρ.matrix := by
  have h := tsum_potential_frame_le K (SubInstrument.relabel e) ρ.posSemidef
  rw [tsum_fintype, Fintype.sum_unique] at h
  exact h

variable {X Z S M V H Q : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [Fintype V]
  [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z]
  {n : ℕ} (T : Tapes n V) (res : (Q → ℕ) → T.Res) (seen : H → Fin n → Multiset V)
  {A : QReg} {N : ℕ} (m₀ : Finset S × M) (i : Fin N → Unit) (E : QReg)
  (e : A ≃ Parallel.reg N (Parallel.wiresOf Z X) i × E) (ρ : SubState (A × Reg X Z S M))

/-- The event family of a target family on the hardwired register. -/
noncomputable def massEv (B : H → (Fin n → Multiset V) → Set (Reg X Z S M)) :
    H → (Fin n → Multiset V) → ∀ {A : QReg}, SubState (A × QReg.of (Reg X Z S M)) → ℝ≥0∞ :=
  fun h d _ ρ ↦ mass (B h d) ρ


/-! ## The layer rule of a forecast-averaged book -/


end leanSphincs.QuantumGame.Multi
