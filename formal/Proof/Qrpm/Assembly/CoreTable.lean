module

public import Proof.Qrpm.Assembly.Freeze
public import Proof.Qrpm.Assembly.MaskCost
public import Proof.Qrom.Assembly.GraphHonest
public import Proof.Quantum.StaticWave.WotsTables

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Core

open Paths Spec QuantumBridge Private StaticWave Security.PrunedGraph Stopped.Grades
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

/-- The structural masks use exactly the private streams. At an inactive
position the graph consumes the public boundary label instead of a secret hash. -/
noncomputable def material (p : Profile) (P : Word) (T : Table) : @Mat p.params :=
  letI := p.params
  let t := Wots.shakeTable P T
  let s := Wots.privSeed
  ⟨Qrom.Graph.parT t s, Qrom.Graph.otsT t s, Qrom.Graph.ftsT t s,
    fun i ↦ if active i then none else some (initialLabels (Qrom.Graph.surT t s) i)⟩

private theorem swap_avg {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (g : A → B → C → ℝ≥0∞) :
    avg (fun a ↦ avg fun b ↦ avg (g a b)) = avg fun c ↦ avg fun a ↦ avg fun b ↦ g a b c :=
  (avg_congr (fun a ↦ avg_comm (g a))).trans (avg_comm _)

theorem avg_perm_le_frozen [Params] (M : Mat) (F : Permutation → ℝ≥0∞) (hF : ∀ σ, F σ ≤ 1) :
    avg F ≤ (avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f ↦
      flag (Function.Injective (capAt M π y f)) * avg fun t ↦
        F (toKeccak (spongePerm (overwrite (frozen M π y f) t) π))) + maskBad M := by
  refine (avg_perm_le M F hF).trans (add_le_add (le_of_eq (avg_congr fun π ↦ ?_)) le_rfl)
  rw [swap_avg]
  refine avg_congr fun y ↦ ?_
  rw [← avg_keys]
  exact freeze_law M π y (fun t ↦ F (toKeccak (spongePerm t π)))

variable {A : Type} [Fintype A] [DecidableEq A] (m₀ : A) (p : Profile)

noncomputable def graphWin (a : Adversary Ports) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  avg fun P : Word ↦ avg fun T : Table ↦ avg fun R : Bases ↦
    avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
      let M := material p P T
      flag (Function.Injective (capAt M π y f)) *
        (spongeHardwiredReadRuntime X Z (frozen M π y f) m₀).evalDist₂ .instruments
          (readGame p P T R π a) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}


variable {q : ℕ}


end leanSphincs.QuantumGame.Qrpm.Core
