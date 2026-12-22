module

public import Proof.Qrpm.Assembly.RecordGame
public import Proof.Qrpm.Assembly.GraphLabels
public import Proof.Qrpm.Assembly.PublishPath

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphKey

open Paths Core GraphLabels Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Security.PrunedGraph Concrete Completeness _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Model
open scoped ENNReal

section rows

variable [Params]

open scoped Classical in
/-- Only the kept levels of the top tree. In particular no chain input appears here. -/
noncomputable def topRows : Finset Paths.Slot :=
  insert (.inl (lastR Qrom.Graph.rootPos)) (Finset.univ.filter fun s ↦
    ∃ (z : ℕ) (h : z ≤ maxLayerHeight) (i : Fin (2 ^ maxLayerHeight)),
      z ≤ keptHeight topLayer ∧ i.val < 2 ^ (keptHeight topLayer - z) ∧
      s = .inl (lastR (GraphCorrectness.treePosition topLayer rootTree z h i)))

noncomputable def restrictKey (w : RevealVals Val topRows) (r : Round) : X :=
  if h : Sum.inl r ∈ topRows then w ⟨.inl r, h⟩ else 0

theorem restrictKey_apply (y : Round → X) (f : JointKey) {r : Round} (h : Sum.inl r ∈ topRows) :
    restrictKey (restrictTo topRows (assignment y f)) r = y r := by
  rw [restrictKey, dite_eq_left h]
  rfl

end rows

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (P : Word) (T : Table) (R : Bases)
  (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) (f : JointKey)


abbrev Mark (M : Type) := KeccakState → X × Z → M → Option X → M


end leanSphincs.QuantumGame.Qrpm.GraphKey
