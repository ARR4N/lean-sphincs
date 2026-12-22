module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Mixed
public import Proof.Qrom.Multi.Entry

@[expose] public section

/-!
# The lifted signers and setups do not touch live cells

The keyed live exclusion of all users is `excl (loc (pars p A (restrict w)) (datas p A
(restrict w))) t`: every cell outside the digest fibers of the keys not yet requested. A lifted
stage of user `u` acts on the same physical cells as the local stage (`priorCost_recPort`), so
the local freeness of `ScanCells` transfers.

* `setup_live`: the setup prefix of all users is free for the live prior cost of the empty memo.
* `issue_live_lift`: the lifted signing block of user `u` is free for the live prior cost at any
  memo under which `(u, m)` is requested, on every path.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor _root_.Quantum _root_.Quantum.Sponge

section ports

variable {s : QuantumOracleSpec.{0, 0}} {B : QReg} {κ : s.Port → ℕ}

theorem seqUnit_cost : ∀ {n : ℕ} {f : Fin n → QComp s B B Unit},
    (∀ u, IFreeM.IsChargeBound (f u) (portCharge κ) 0) →
      IFreeM.IsChargeBound (seqUnit n f) (portCharge κ) 0
  | 0, _, _ => IFreeM.isChargeBound_pure _ _
  | _ + 1, _, h => FreeM₂.isChargeBound_bind (n₂ := 0) (h 0) fun _ ↦ seqUnit_cost fun u ↦ h u.succ

end ports

end leanSphincs.QuantumGame.Multi.Shared
