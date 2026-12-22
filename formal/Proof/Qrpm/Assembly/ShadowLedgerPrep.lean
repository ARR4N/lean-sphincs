module

public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# The shadow ledger event in a prepared world

The ledger facts of `ShadowLedger` from `Pruning.Prepared π p P T y f t` alone: the one-call
exposure (`predicted_access_prepared`, at geometric grade `2^72`) and the initial state
(`initial_not_bad_prepared`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
open GraphRuntime.Staged.Pruning (Store Prepared)

variable {M : Type} {π : Equiv.Perm (X × Z)} {p : Profile} {P : Word} {T : Table}
  {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z} {j : @Journal p.params}

section access

open scoped Classical
open StaticWave.Cut

variable [Fintype M] [DecidableEq M]


end access

/-- **Initially not bad in a prepared world**: databases supported on the static registry are
outside the ledger event, for every disclosure, actual hardwire and memory. -/
theorem initial_not_bad_prepared (h : Prepared π p P T y f t) {D : DbReg X Z}
    (h1 : letI := p.params; ∀ z, (D.1 z).isSome →
      z ∈ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2)
    (h2 : letI := p.params; ∀ x, (D.2.1 x).isSome → x ∈ SkeletonMixed.trialRates (material p P T) y)
    (h3 : letI := p.params; ∀ x, (D.2.2 x).isSome →
      x ∈ SkeletonMixed.trialXis (material p P T) y π t.2.1)
    (W : Hw X Z) (m : Finset (@Joint.Coord p.params) × M)
    (d : Multiset (@Security.ForsPrice.View p.params)) :
    (D, W, m) ∉ bad (M := M) π p P T y f t j d :=
  initial_not_bad h.sep h.apart h1 h2 h3 W m d

end leanSphincs.QuantumGame.Qrpm.Book

end
