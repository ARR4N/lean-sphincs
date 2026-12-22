module

public import Proof.Quantum.Sanity.Game
public import Proof.Spec.Eager

/-! # The quantum game on a classical adversary

An adversary of the classical game (`Model/SufCma.lean`) is embedded as an adversary of the
quantum game (`Model/Quantum/SufCma.lean`) by `ofClassical`: each permutation call becomes one
round of the superposition port on a basis input, and each signing request a classical request.
At width `1`, the embedded adversary has the advantage of the classical one, with its depth read
as the classical count `direct` and the quantum kinds of work read as the classical kinds of the
same names (`advantage_ofClassical`). So quantum strong unforgeability at width `1` bounds the
advantage of every classical adversary (`StronglyUnforgeable.classical_advantage_le`). At a larger
width, each call of the classical adversary is still one round, but `width` queries of work. -/

@[expose] public section

namespace leanSphincs.QuantumSanity

open _root_.Quantum OracleComp OracleSpec Model.Quantum ENNReal MeasureTheory

variable {width : ℕ} {α : Type} {σ : Equiv.Perm Model.KeccakState}

/-- A program that runs as a classical sampler at `σ` gives each event the sampler's probability. -/
theorem Agrees.evalDist₂_apply {x : QuantumOracleComp (QuantumRandomPermutationOracles width) α}
    {p : ProbComp α} (h : Agrees σ x p) (E : Set α) :
    letI : MeasurableSpace α := ⊤
    (permutationRuntime width σ).evalDist₂ .instruments x (SubState.basis ()) E =
      Pr{let a ← p}[a ∈ E] := by
  let : MeasurableSpace α := ⊤
  change ((permutationRuntime width σ).run₂ .instruments x).outcomeMeasure _ E = _
  rw [h]
  erw [outcomeMeasure_run₂_toQuantumAt_coinImpl]
  have htrace : ((SubState.basis ()).prod (permutationRuntime width σ).init).matrix.trace.re = 1 := by
    rw [SubState.trace_re_prod]
    simp [permutationRuntime, Matrix.trace]
    rfl
  rw [smul_apply, htrace, ENNReal.ofReal_one, one_smul]
  exact (prEvent_eq_evalDist p (· ∈ E) measurable_from_top).symm

/-- A program that runs as the classical sampler `p σ` at every permutation `σ` gives each event,
over a uniform random permutation, the probability of the samplers over a uniform permutation. -/
theorem runWithRandomPermutation_eq_of_agrees
    {x : QuantumOracleComp (QuantumRandomPermutationOracles width) α}
    {p : Equiv.Perm Model.KeccakState → ProbComp α} (h : ∀ σ, Agrees σ x (p σ)) (E : Set α) :
    runWithRandomPermutation width x E =
      Pr{let a ← Model.uniformPermutation >>= p}[a ∈ E] := by
  let := SampleableType.ofFintype (Equiv.Perm Model.KeccakState)
  rw [runWithRandomPermutation, prEvent_bind_eq_sum_fintype, Model.uniformPermutation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, (h τ).evalDist₂_apply]

/-- The quantum kinds of work as the classical kinds of the same names. -/
def classicalKind : QueryKind ↪ Model.QueryKind where
  toFun
    | .signingRequests => .signingRequests
    | .targetSigningRequests => .targetSigningRequests
    | .direct => .direct
    | .keygen => .keygen
    | .signer => .signer
    | .verifier => .verifier
  inj' a b h := by cases a <;> cases b <;> first | rfl | cases h

@[simp] theorem classicalKind_signingRequests : classicalKind .signingRequests = .signingRequests := rfl
@[simp] theorem classicalKind_targetSigningRequests :
    classicalKind .targetSigningRequests = .targetSigningRequests := rfl
@[simp] theorem classicalKind_direct : classicalKind .direct = .direct := rfl
@[simp] theorem classicalKind_keygen : classicalKind .keygen = .keygen := rfl
@[simp] theorem classicalKind_signer : classicalKind .signer = .signer := rfl
@[simp] theorem classicalKind_verifier : classicalKind .verifier = .verifier := rfl

section game

variable {numUsers : ℕ} {Seed PublicKey SecretKey Message Signature : Type}
  [DecidableEq Message] [DecidableEq Signature]
  (scheme : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)

/-- If the adversary's phase recorded all requests in `signingRequests` and left
`targetSigningRequests`, `keygen` and `verifier` at zero, the quantum reading at width `1` and the
classical reading agree on the win, the depth is the classical count `direct`, and they agree on
each quantum kind. -/
theorem quantumResult_eq_classicalResult
    (run : (Fin numUsers → (PublicKey × SecretKey) × ℕ) ×
      ((Fin numUsers × Message × Signature) ×
        QueryLog (Model.SigningOracle numUsers Message Signature) × Model.QueryCounts) ×
      (Bool × ℕ))
    (hsign : run.2.1.2.2 .signingRequests = run.2.1.2.1.length)
    (htarget : run.2.1.2.2 .targetSigningRequests = 0) (hkeygen : run.2.1.2.2 .keygen = 0)
    (hverifier : run.2.1.2.2 .verifier = 0) :
    let result := quantumResult 1 (∑ user, (run.1 user).2) (adversaryView run.2.1) run.2.2
    result.won = (classicalResult run).won ∧ result.depth = (classicalResult run).counts .direct ∧
      ∀ kind, result.counts kind = (classicalResult run).counts (classicalKind kind) := by
  obtain ⟨keys, ⟨forgery, log, counts⟩, verified, calls⟩ := run
  refine ⟨?_, ?_, fun kind ↦ ?_⟩
  · simp [quantumResult, classicalResult, adversaryView, toSigningLog, Prod.ext_iff]
  · simp [quantumResult, classicalResult, adversaryView, Model.QueryCounts.single]
  · cases kind <;>
      simp_all [quantumResult, classicalResult, adversaryView, toSigningLog,
        Model.QueryCounts.single, List.countP_map, Function.comp_def]
    -- `targetSigningRequests`: the same count, through the two shapes of a log entry
    rfl

omit [DecidableEq Message] [DecidableEq Signature] in
/-- The adversary's phase of the classical game records all requests in `signingRequests`
and leaves `targetSigningRequests`, `keygen` and `verifier` at zero. -/
theorem counts_of_mem_support_classicalRun
    (adversary : Model.Adversary numUsers PublicKey Message Signature)
    {run} (hrun : run ∈ support (classicalRun scheme adversary)) :
    run.2.1.2.2 .signingRequests = run.2.1.2.1.length ∧
      run.2.1.2.2 .targetSigningRequests = 0 ∧ run.2.1.2.2 .keygen = 0 ∧
      run.2.1.2.2 .verifier = 0 := by
  simp only [classicalRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrun
  obtain ⟨keys, -, z, hz, v, -, rfl⟩ := hrun
  exact ⟨Transfer.signingRequests_eq_length_of_mem_support scheme _ _ [] 0 rfl z hz,
    count_eq_zero_of_mem_support scheme _ _ (by decide) (by decide) (by decide) [] 0 rfl z hz,
    count_eq_zero_of_mem_support scheme _ _ (by decide) (by decide) (by decide) [] 0 rfl z hz,
    count_eq_zero_of_mem_support scheme _ _ (by decide) (by decide) (by decide) [] 0 rfl z hz⟩

/-- **The quantum game on an embedded classical adversary.** At width `1`, the classical adversary
`adversary`, run as the quantum adversary `ofClassical _ adversary`, has in the quantum game the
probability of winning it has in the classical game, with the depth read as the classical count
`direct` and the counting mode read as the classical kinds of the same names. -/
theorem advantage_ofClassical (depth maxSignings : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    advantage scheme 1 depth maxSignings countingMode q (ofClassical Nat.one_pos adversary) =
      Pr{let result ← Model.runWithRandomPermutation (Model.forgeryGame scheme adversary)}[
        result.won = true ∧ result.counts .direct ≤ depth ∧
          result.counts.work (countingMode.map classicalKind) ≤ q ∧
          result.counts .targetSigningRequests ≤ maxSignings] := by
  rw [advantage, runWithRandomPermutation_eq_of_agrees
      (fun σ ↦ agrees_forgeryGame scheme Nat.one_pos adversary),
    (Model.runWithRandomPermutation_evalDistEq _).prEvent_eq,
    forgeryGame_eq_map_classicalRun]
  simp only [simulateQ_map, ← map_bind, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun run hrun ↦ ?_
  simp only [mem_support_bind_iff] at hrun
  obtain ⟨σ, -, hrun⟩ := hrun
  obtain ⟨hsign, htarget, hkeygen, hverifier⟩ := counts_of_mem_support_classicalRun scheme
    adversary (support_simulateQ_subset _ _ hrun)
  obtain ⟨hwon, hdepth, hcounts⟩ :=
    quantumResult_eq_classicalResult run hsign htarget hkeygen hverifier
  simp only [Set.mem_ofPred_eq, hwon, hdepth, QueryCounts.work, Model.QueryCounts.work,
    Finset.sum_map, hcounts, classicalKind_targetSigningRequests]

/-- **Quantum strong unforgeability bounds every classical adversary.** If the scheme is strongly
unforgeable in the quantum game at width `1`, then for every number of users from `1` to
`maxUsers`, every classical adversary has advantage at most `bound` in the classical game with work
at most `classicalQ` in any counting mode that contains `direct` and the classical kinds of
`countingMode`, for `classicalQ` at most `depth` and at most `q`. -/
theorem StronglyUnforgeable.classical_advantage_le {maxUsers depth maxSignings : ℕ}
    {countingMode : Finset QueryKind} {q : ℕ} {bound : ℝ≥0∞}
    (h : StronglyUnforgeable scheme maxUsers 1 depth maxSignings countingMode q bound)
    (h₁ : 1 ≤ numUsers) (h₂ : numUsers ≤ maxUsers)
    {classicalMode : Finset Model.QueryKind} (hdirect : .direct ∈ classicalMode)
    (hmode : countingMode.map classicalKind ⊆ classicalMode)
    {classicalQ : ℕ} (hdepth : classicalQ ≤ depth) (hq : classicalQ ≤ q)
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    Model.advantage scheme maxSignings classicalMode classicalQ adversary ≤ bound := by
  refine le_trans ?_ ((advantage_ofClassical scheme depth maxSignings countingMode q adversary) ▸
    h numUsers h₁ h₂ (ofClassical Nat.one_pos adversary))
  refine prEvent_mono _ _ _ fun result ⟨hwon, hwork, htarget⟩ ↦ ⟨hwon, ?_, ?_, htarget⟩
  · exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hdirect)
      (hwork.trans hdepth)
  · exact le_trans (Finset.sum_le_sum_of_subset hmode) (hwork.trans hq)

end game

end leanSphincs.QuantumSanity
