module

public import Proof.Quantum.Compat.Oracles
public import Proof.Quantum.Sponge.Assembly.Collision
public import Proof.Quantum.Sponge.Target

@[expose] public section

open scoped ENNReal
open Finset

namespace Quantum.Sponge

open Quantum.Qrom

/-- A one-block chain/leaf input: 20-byte parameter, 22-byte address and
20-byte payload. Keccak's pad10*1 begins at bit 496 and ends at bit 1087. -/
def addressedBlock (p : Bits 160) (a : Bits 176) (m : Bits 160) : KeccakRate :=
  Fin.append p (Fin.append a (Fin.append m (fun i : Fin 592 ↦
    if i.val = 0 ∨ i.val = 591 then 1 else 0)))

/-- The first 20 bytes of the output rate. -/
def truncate160 (x : KeccakRate) : Bits 160 := fun i ↦ x (Fin.castAdd 928 i)

theorem card_truncate160_fiber (y : Bits 160) :
    #(univ.filter fun x : KeccakRate ↦ truncate160 x = y) = 2 ^ 928 := by
  calc #(univ.filter fun x : KeccakRate ↦ truncate160 x = y)
      = #(univ.filter fun p : Bits 160 × Bits 928 ↦ p.1 = y) :=
        card_equiv (Fin.appendEquiv (α := ZMod 2) 160 928).symm fun x ↦ by
          simp only [mem_filter, mem_univ, true_and]
          rfl
    _ = Fintype.card (Bits 928) := card_filter_fst_eq y
    _ = 2 ^ 928 := card_bits _

open scoped Classical in


universe u


end Quantum.Sponge

end
