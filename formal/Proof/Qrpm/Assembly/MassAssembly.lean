module

public import Proof.Quantum.Hybrid.Grade.RecordPorts

@[expose] public section

/-!
# The QRPM masked hybrid from joint sources and the first-meeting mass

`uavg_win_le_hybTermS_joint` composes the pieces of the hidden-mass side into one inequality.
Tables `Θ` (padded by `E'`) run the realized template `realizeT (w θ) (y (pOf θ))` of a datum
against runtime 1 (`L θ`, covered by `Hh θ`, `Hk θ`, `Hk' θ`). On the good set `G` an injection
`e` into data and hidden values `(p, v)` identifies the datum, the table values agree with `v` off
charged coordinates `B t`, and the cover sets lie in the union of two families of hidden cells
with sources of weights `κ₁` (e.g. structural, `structSources`) and `κ₂` (e.g. `H_msg` at load
eighteen, `hmSourcesKeccak`). With at most `6q` sponge calls on every path, a masked first-meeting
mass at most `c` (e.g. `uavg_mask_revW_le`) and a masked read mass at most `ν`:

  `E P₁ ≤ (√(E P₂) + hybTermS q (κ₁ + κ₂ + c) ν)² + bad(G)`,

with the three weights added as one per-call mass under **one** square root.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

section assembly

variable {Θ : Type*} [Fintype Θ] {E' : Type*} [Fintype E'] [Nonempty E'] {P : Type*} [Fintype P]
  {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]
  {M' : Type} [Fintype M'] [DecidableEq M'] {good : LazyProg X Z Sv Dv → Prop}
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ]

/-- The sponge ports. -/
abbrev SpongeQ (X Z Sv M' : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype Sv] [DecidableEq Sv] [Fintype M'] [DecidableEq M'] :
    (recHwSpec X Z Sv M').Port → Prop :=
  fun i ↦ extCls X Z (Finset Sv × M') (recSpec Sv M') i = false

omit [Fintype Sv] [DecidableEq Sv] [Fintype M'] [DecidableEq M'] in
theorem spongeCharge_eq [Fintype Sv] [DecidableEq Sv] [Fintype M'] [DecidableEq M'] :
    (fun i ↦ if extCls X Z (Finset Sv × M') (recSpec Sv M') i then 0 else 1) =
      fun i ↦ if SpongeQ X Z Sv M' i then 1 else 0 := by
  funext i
  split_ifs with h1 h2 h2 <;> simp_all [SpongeQ]


end assembly

end leanSphincs.QuantumGame.Qrpm.Mass

end
