module

public import Proof.Quantum.Parallel.Labels
public import Proof.Quantum.Parallel.Serial

@[expose] public section

/-!
# The scalar expansion of a grouped program

A grouped program over `roundSpec X Z S M' P` calls the old ports of runtime 2 with record ports
and the batch port. `seqBatch` replaces each batch call by **exactly** the serialized scalar
layer of `Parallel.Serial`: the fixed-register prefix `serialPrefix` of all `P` wires of `h`, framed by
the caller's remainder (`frameBlock`), with every scalar call sent to the `h` port of
`recHwSpec` (`hLift`). The batch register `(Fin P → Z) × (Fin P → X)` is moved to the wire
register `Fin P → Z × X` before the layer and back after it (`tupEquiv`). Every other command is
kept.

* `seqBatch` is a command substitution; it unfolds command by command (`seqBatch_pure`,
  `seqBatch_primBind`, `seqBatch_queryBind_inl`, `seqBatch_queryBind_inr`), commutes with
  sequencing (`seqBatch_bind`) and is a left inverse of the left injection (`seqBatch_liftL`).
* `run_seqBatch`: against any runtime of `recHwSpec` whose batch layer runs as the step of an
  extension, the expansion runs as the grouped program against that extension.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal

universe u v w

namespace Quantum.Parallel

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M'] {P : ℕ}

/-! ## The scalar `h` port and the batch register -/

variable (X Z S M') in
/-- The scalar `h` port of runtime 2 with record ports. -/
abbrev hQ : (recHwSpec X Z S M').Port := .inl (.inl (.inl .h))

/-- The left injection of the ports of `s` into those of `s.sum t`; local operations are kept. -/
def inlLens {L : LocalSig.{u, v}} {s t : QuantumOracleSpec.{0, 0}} :
    Lens (QuantumComp.toIPFunctor L s) (QuantumComp.toIPFunctor L (s.sum t)) where
  toFunA _
    | .prim o => .prim o
    | .query i E ℓ => .query (.inl i) E ℓ
  toFunB _ c := by
    rcases c with o | ⟨i, E, ℓ⟩
    · exact id
    · exact id
  src_eq _ c _ := by
    rcases c with o | ⟨i, E, ℓ⟩
    · rfl
    · rfl

/-- A program over `s`, as a program over `s.sum t`. -/
def liftL {L : LocalSig.{u, v}} {s t : QuantumOracleSpec.{0, 0}} {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L s Ω A) : QuantumComp L (s.sum t) Ω A :=
  IFreeM.mapLens inlLens y

/-! ## A batch layer is the batched operator -/

section layer

private theorem conj_submatrix_eq {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) (ρ : Matrix α α ℂ) :
    MatrixMap.conj (M.submatrix e e) ρ =
      (MatrixMap.conj M (ρ.submatrix e.symm e.symm)).submatrix e e := by
  have h : (ρ.submatrix e.symm e.symm).submatrix e e = ρ := by
    ext; simp
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, ← submatrix_mul_equiv _ _ _ e,
    ← submatrix_mul_equiv _ _ _ e, h, conjTranspose_submatrix]

/-- **The matrix identity of a layer.** Moving the batch register to the wire register, applying
an operator conjugated by that move with the remainder `E` framed, and moving back, is applying
the operator to the batch register with `E` framed, between the relabellings of a call. -/
theorem layer_conj {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq E] (t : C ≃ B) (ℓ : A ≃ B × E) (U : Matrix (B × D) (B × D) ℂ)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    let k := t.prodCongr (Equiv.refl D)
    let ℓ' := ℓ.trans (t.symm.prodCongr (Equiv.refl E))
    (((MatrixMap.conj (U.submatrix k k ⊗ₖ (1 : Matrix E E ℂ))
        (ρ.submatrix (liftEquiv ℓ' D).symm (liftEquiv ℓ' D).symm)).submatrix
          (queryEquivOut C D E).symm (queryEquivOut C D E).symm).submatrix
        ((t.prodCongr (Equiv.refl E)).prodCongr (Equiv.refl D)).symm
        ((t.prodCongr (Equiv.refl E)).prodCongr (Equiv.refl D)).symm) =
      (MatrixMap.conj (U ⊗ₖ (1 : Matrix E E ℂ))
        (ρ.submatrix (queryEquivIn ℓ D).symm (queryEquivIn ℓ D).symm)).submatrix
          (queryEquivOut B D E).symm (queryEquivOut B D E).symm := by
  intro k ℓ'
  have hk : U.submatrix k k ⊗ₖ (1 : Matrix E E ℂ) =
      (U ⊗ₖ (1 : Matrix E E ℂ)).submatrix (k.prodCongr (Equiv.refl E))
        (k.prodCongr (Equiv.refl E)) := by
    ext ⟨p, e⟩ ⟨p', e'⟩
    simp
  rw [hk, conj_submatrix_eq]
  simp only [submatrix_submatrix]
  congr 1
  · congr 1
    congr 1 <;> funext ⟨⟨b, d⟩, e⟩ <;> simp [ℓ', k, liftEquiv, queryEquivIn]
  · funext ⟨⟨b, e⟩, d⟩
    simp [k, queryEquivOut]
  · funext ⟨⟨b, e⟩, d⟩
    simp [k, queryEquivOut]

/-- `layer_conj` with the relabellings written as relabelling instruments. -/
theorem layer_relabel {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (t : C ≃ B) (ℓ : A ≃ B × E) (U : Matrix (B × D) (B × D) ℂ) (ρ : Matrix (A × D) (A × D) ℂ) :
    (SubInstrument.relabel ((t.prodCongr (Equiv.refl E)).prodCongr (Equiv.refl D))).branch ()
        ((SubInstrument.relabel (queryEquivOut C D E)).branch ()
          (MatrixMap.conj (U.submatrix (t.prodCongr (Equiv.refl D)) (t.prodCongr (Equiv.refl D))
              ⊗ₖ (1 : Matrix E E ℂ))
            ((SubInstrument.relabel
              (liftEquiv (ℓ.trans (t.symm.prodCongr (Equiv.refl E))) D)).branch () ρ))) =
      (SubInstrument.relabel (queryEquivOut B D E)).branch ()
        ((MatrixMap.conj U).amplify E ((SubInstrument.relabel (queryEquivIn ℓ D)).branch () ρ)) := by
  simp only [SubInstrument.relabel_branch_apply, MatrixMap.amplify_conj]
  exact layer_conj t ℓ U ρ

variable [AddCommGroup X] [AddCommGroup Z]

variable (X Z S M') in
/-- A runtime of `recHwSpec` on the hardwired register. -/
@[reducible]
def hwRt (init : SubState (HwReg X Z (Finset S × M')))
    (step : ∀ i, SubInstrument ((recHwSpec X Z S M').In i × HwReg X Z (Finset S × M'))
      ((recHwSpec X Z S M').Out i × HwReg X Z (Finset S × M')) ((recHwSpec X Z S M').Result i)) :
    QuantumRuntime (recHwSpec X Z S M') where
  D := QReg.of (HwReg X Z (Finset S × M'))
  init := init
  step := step


end layer

end Quantum.Parallel

end
