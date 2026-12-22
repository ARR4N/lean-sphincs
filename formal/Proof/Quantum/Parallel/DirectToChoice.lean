module

public import Proof.Quantum.Compat.Game
public import Proof.Quantum.Choice.Basic

@[expose] public section

/-!
# Classical port vectors as coherently chosen slots

Let `e : C ≃ R false ⊕ R true` be an arbitrary split of a register `C`. A direct layer with a
classical port vector `b : Fin P → Bool` is a coherent-choice layer on `Fin P → C` restricted to
the basis states whose slot `j` lies in the summand `R (b j)`: the basis injection
`coherent e b v j = e.symm (inl (v j))` for `b j = false` and `e.symm (inr (v j))` for
`b j = true` (`slot`). The coherent action preserves each summand and agrees there with the port's
action (`slot_perm`), so it intertwines the two layers (`coherent_act`).

The compiler `toChoice` replaces each direct layer by one coherent layer through this injection
(`Proof.Quantum.Parallel.Inject`), with no dummy wire and no ancillary register. For any family of
actions, the compiled adversary `directToChoice e a` has the same fixed-world law, including the
signing log (`lawOf_directToChoice`), the same `q` and `s` (`bounded_directToChoice`) and the same
sampled winning mass (`sampledWin_directToChoice`). Security of the coherent-choice game therefore
gives security of the direct game with the same bound (`secure_of_choice`), for every width,
including `P = 0`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum

variable {Ω : Type} {R : Bool → QReg} {C : QReg} {P : ℕ}

/-- The register family of the coherent-choice layer: one port, whose register is `C`. -/
abbrev choiceFam (C : QReg) : Unit → QReg := fun _ ↦ C

/-- The port vector of a coherent-choice layer. -/
abbrev choicePorts (P : ℕ) : Fin P → Unit := fun _ ↦ ()

/-- A slot of port `b`, as the summand `R b` of `C`. -/
def slot (e : C ≃ R false ⊕ R true) : (b : Bool) → R b → C
  | false, x => e.symm (.inl x)
  | true, x => e.symm (.inr x)

theorem slot_injective (e : C ≃ R false ⊕ R true) (b : Bool) : Function.Injective (slot e b) := by
  cases b <;> intro x y h <;> simpa [slot] using h

/-- The coherent action fixes the summand of each port and acts there as the port. -/
theorem slot_perm (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) (b : Bool) (x : R b) :
    Choice.perm e A (slot e b x) = slot e b (A b x) := by
  cases b <;> simp [slot, Choice.perm]

/-- The basis injection of a classical port vector into the coherent slots. -/
def coherent (e : C ≃ R false ⊕ R true) (b : Fin P → Bool) (v : reg P R b) :
    reg P (choiceFam C) (choicePorts P) :=
  fun j ↦ slot e (b j) (v j)

theorem coherent_injective (e : C ≃ R false ⊕ R true) (b : Fin P → Bool) :
    Function.Injective (coherent e b) :=
  fun _ _ h ↦ funext fun j ↦ slot_injective e (b j) (congrFun h j)

/-- **Intertwining**: the coherent layer applies the direct layer on the image. -/
theorem coherent_act (e : C ≃ R false ⊕ R true) (A : QuantumGame.Action R) (b : Fin P → Bool)
    (v : reg P R b) :
    coherent e b (act P A b v) =
      act P (Choice.choiceAct e A) (choicePorts P) (coherent e b v) :=
  funext fun j ↦ (slot_perm e A (b j) (v j)).symm


end leanSphincs.QuantumGame.Parallel
