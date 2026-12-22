module

public import Proof.Quantum.Results.Translate
public import Proof.Quantum.Results.Transcript
public import Proof.Qrpm.Multi.One
import Proof.Quantum.Results.HonestCalls
import Proof.Quantum.Results.SeedVector

/-!
# From the scheme's forgery game to the coherent permutation estimates

First compare the two tests on each run at a fixed permutation and seed vector. Then average
with the actual seed law of `Spec.scheme`. The tests read only the adversary's work, so the honest
parties' calls of `π` are set to zero first (`forget`). For one key, erasing the unique user index also
preserves the exact mass, without a loss in width, rounds or signing requests.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open MeasureTheory _root_.Quantum
open scoped ENNReal

variable {n P : ℕ}

/-- Relabelling recorded runs by the verification test preserves the accepting event. -/
private theorem fixed_win (p : Spec.Profile) (w : Multi.PermWorld n) (s B q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) (E : Set Model.Quantum.GameResult)
    (hE : ∀ h (r : Run n), judge P h r ∈ E ↔ Multi.winsWithin h q B s (pack r)) :
    letI : MeasurableSpace Model.Quantum.GameResult := ⊤
    let h := Multi.permHonest p w
    let sk := fun u ↦ (deterministic w.1 ((Spec.scheme p).generateKeys (w.2 u))).2
    let x := Model.Quantum.runAdversary (Spec.scheme p) sk (a (fun u ↦ (h u).pk))
    (Model.Quantum.permutationRuntime P w.1).evalDist₂ .instruments
        (x.map (judge P h)) (SubState.basis ()) E =
      Multi.winWithin (Multi.choicePermutations P w) h q B s (translate a) := by
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  let : MeasurableSpace (Run n) := ⊤
  intro h sk x
  refine Eq.trans ?_ (run_eq p w h sk
    (fun u m ↦ (deterministic w.1
      (Model.withQueryCost Model.permutationCallCost ((Spec.scheme p).sign (sk u) m))).2)
    (fun A u m ↦ run_sign_cost P w.1 p (sk u) m (B := A)) a {z | Multi.winsWithin h q B s z})
  have tests : judge P h ⁻¹' E = pack ⁻¹' {z | Multi.winsWithin h q B s z} :=
    Set.ext (hE h)
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map, SubInstrument.outcomeMeasure_map_eq_map
    (f := judge P h) measurable_from_top, Measure.map_apply measurable_from_top
    MeasurableSpace.measurableSet_top, tests]
  rfl

/-- An event that does not read the honest parties' calls of `π` has the same probability after
they are set to zero. -/
private theorem evalDist_forget (σ : Equiv.Perm Model.KeccakState)
    (x : Model.Quantum.QuantumOracleComp (Model.Quantum.QuantumRandomPermutationOracles P)
      Model.Quantum.GameResult)
    (E : Set Model.Quantum.GameResult) (hinv : forget ⁻¹' E = E) :
    letI : MeasurableSpace Model.Quantum.GameResult := ⊤
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments x (SubState.basis ()) E =
      (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments (x.map forget)
        (SubState.basis ()) E := by
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map,
    SubInstrument.outcomeMeasure_map_eq_map (f := forget) measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, hinv]

/-- A test agreeing on every recorded run has exactly the coherent game's winning mass. -/
private theorem event_eq (p : Spec.Profile) (s B q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) (E : Set Model.Quantum.GameResult)
    (hinv : forget ⁻¹' E = E)
    (hE : ∀ h (r : Run n), judge P h r ∈ E ↔ Multi.winsWithin h q B s (pack r)) :
    Model.Quantum.runWithRandomPermutation P (Model.Quantum.forgeryGame (Spec.scheme p) P a) E =
      Multi.rpmChoiceWinWithin p q B s (translate a) := by
  rw [Multi.rpmChoiceWinWithin, Multi.sampledWinWithin_uniform, avg_prod]
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  change avg (fun σ : Equiv.Perm Model.KeccakState ↦
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
      (Model.Quantum.forgeryGame (Spec.scheme p) P a) (SubState.basis ()) E) = _
  refine avg_congr fun σ ↦ ?_
  rw [evalDist_forget σ _ E hinv, Model.Quantum.forgeryGame, QuantumComp₂.bind_eq,
    QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc]
  rw [seed_vector (n := n) (P := P) σ p
    (fun z ↦ Model.Quantum.runClassical
      (Model.withQueryCost Model.permutationCallCost ((Spec.scheme p).generateKeys z)))
    (fun z ↦ (deterministic σ ((Spec.scheme p).generateKeys z),
      (deterministic σ (Model.withQueryCost Model.permutationCallCost
        ((Spec.scheme p).generateKeys z))).2))
    (fun z ↦ run_generate_cost P σ p z)]
  refine avg_congr fun z ↦ Eq.trans ?_ (fixed_win p (σ, z) s B q a E hE)
  simp only [QuantumRuntime.evalDist₂, QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc,
    QuantumRuntime.run₂_bind, run_verify_cost, SubInstrument.pure_bind, QuantumComp₂.pure_eq,
    QuantumRuntime.run₂_pure, QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
  -- the same run, read by `judge`: the honest parties' calls of `π` are set to zero
  congr 3
  funext r
  congr 1
  unfold forget judge
  congr 1
  funext kind
  cases kind <;> rfl

/-- With depth at most `q`, charging the signing requests across all users to `B` matches the
coherent multi-user game exactly. -/
theorem advantage_eq (p : Spec.Profile) (s B q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P q s {.signingRequests} B a =
      Multi.rpmChoiceWinWithin p q B s (translate a) := by
  unfold Model.Quantum.advantage
  refine event_eq p s B q a _ ?_ fun h r ↦ ?_
  · ext r
    simp [forget, Model.Quantum.QueryCounts.work]
  · simp [← test_iff P h s B q r, Model.Quantum.QueryCounts.work]

/-- With one user, both signing limits apply to the same requests. Taking both limits to be
`s` gives the single-key game with signing limit `s`. -/
theorem advantage_one (p : Spec.Profile) (s d : ℕ)
    (a : Model.Quantum.Adversary 1 P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P d s {.signingRequests} s a =
      Parallel.rpmChoiceWinWithin p d s (Multi.toParallel (translate a)) := by
  rw [advantage_eq, Multi.rpmChoiceWinWithin_one, min_self]

end leanSphincs.QuantumGame.ModelBridge
