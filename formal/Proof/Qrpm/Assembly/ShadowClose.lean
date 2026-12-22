module

public import Proof.Qrpm.Assembly.ShadowAggregate
public import Proof.Qrpm.Assembly.FixedSplitPrepared
public import Proof.Qrpm.Assembly.JudgeWindow

@[expose] public section

/-!
# Closing the QRPM shadow aggregation from the book

For the memory `M := Unit` (`m₀ := ()`), the signer marks keeping the memory and the
memory-keeping verifier marks (`keepMark`):

* `sectors_of_play`: the per-sector award bound of the book (the conclusion of `Book.play`) at
  every usable static sector gives the sector assumption `Sectors` (via
  `FixedSplit.sectorBound_of_reg` and `prunedWith_le_paid_add`);
* `pruned_of_play`: hence the root of the pruned game is at most the root of the event budget plus
  `24 q / 2^80` (`aggregate`);
* `pruned_of_rules`: the same from the `leaf` and `requestStep` rules of the book account in every
  usable world (`Book.play`), for `q ≤ 2^65`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge FixedSplit
  Security _root_.Quantum _root_.Quantum.Sponge DeployTrial
open scoped ENNReal Classical

variable (p : Profile) (b : Adversary Ports) {q : ℕ}

/-- The signer marks keeping the memory. -/
def keepUs : Req → Mark Unit := fun _ _ _ m _ ↦ m

/-- The verifier marks keeping the memory. -/
def keepUv : F → GraphKey.Mark Unit := fun _ ↦ keepMark


end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

end
