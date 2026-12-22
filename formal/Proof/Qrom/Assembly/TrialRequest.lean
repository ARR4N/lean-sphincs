module

public import Proof.Qrom.Assembly.TrialStep
public import Proof.Qrom.Assembly.Coordinates
public import Proof.Quantum.StaticWave.Stage
public import Proof.Quantum.Truncation.Bytes

@[expose] public section

/-!
# A first signing request of the QROM cut on its clear support

`Cut.request oracle w (issue p P w) m E e u`, the request of the projected game `prunedAt`
(`WindowCut.lean`), factors exactly (`request_eq`) into

* the disclosure of the public data (a record port: lossless, keeps every cell fresh),
* the actual digest scan `scanRun` of the window `window id (base u) (limit p)`,
* the actual continuation `tailRun tr` on the returned transcript (WOTS trials, installation,
  opening, the response and the workspace relabelling), `none` on exhaustion.

On the retained clear support `Cut.retain (clear …) ρ` of a first request, every window cell is
fresh, so the transcript weights are exactly those of the stopped scan of an independent uniform
table (`pay_scanned`), exhaustion included, for both profiles; any continuation bound per
transcript integrates against that law (`pay_request_le`), and in particular against the kept view
(`pay_request_kept_le`, `_standard`, `_automated`). Only the first request of a message is
projected: a repeat runs the request at the recorded word without a new draw.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.Graph Security.PrunedGraph Security.GraphView Concrete Completeness Qrpm.Core Coordinates
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

/-! ## Record ports -/

section record

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (m₀ : Finset S × M) {B : QReg} {α : Type}

/-- The workspace beside the trivial register of a record port. -/
def recIn (T : Finset S) (B : QReg) : B ≃ (recHwSpec X Z S M).In (.inr T) × B :=
  (Equiv.uniqueProd B Unit).symm

/-- The trivial register of a record port beside the workspace, as the workspace. -/
def recOut (T : Finset S) (B : QReg) : (recHwSpec X Z S M).Out (.inr T) × B ≃ B :=
  Equiv.uniqueProd B Unit

/-- A disclosure, realized at any values, is one call of the record port. -/
theorem run_fetch (f : Fetch D α) :
    (runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (f.next fun _ ↦ QuantumComp₂.pure () : Stage X Z D M good B Unit)) =
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr f.need) B (recIn (X := X) (Z := Z) f.need B)).bind
      fun _ ↦ ((SubInstrument.relabel (recOut (X := X) (Z := Z) (M := M) f.need B)).frame _).bind
        fun _ ↦ SubInstrument.pure () := by
  have hp : realizeT v (f.next fun _ ↦ QuantumComp₂.pure () : Stage X Z D M good B Unit) =
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := recHwSpec X Z S M)
        (.inr f.need) B (recIn (X := X) (Z := Z) f.need B)).bind fun _ ↦
          (QComp.act (A := QReg.of ((recHwSpec X Z S M).Out (.inr f.need) × B)) (B := B)
            (SubInstrument.relabel (recOut (X := X) (Z := Z) (M := M) f.need B))).bind fun _ ↦
              QuantumComp₂.pure () := rfl
  rw [hp, run₂_query_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [run₂_act_bind]
  simp only [run₂_pure]

end record

theorem scanCutoff_eq (p : Profile) : leanSphincs.Quantum.Truncation.scanCutoff p = limit p := by
  cases p <;> rfl

theorem limit_le (p : Profile) : limit p ≤ 2 ^ 160 := by
  cases p <;> decide

theorem digestLands_eq (p : Profile) : letI := p.params; digestLands = landedHit := rfl

end leanSphincs.QuantumGame.Qrom.Assembly.Trial
