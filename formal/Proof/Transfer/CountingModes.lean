module

public import Proof.Transfer.SingleUser
public import Proof.Transfer.StatementGame
public import Proof.Signing.Costed
public import Proof.Spec.Eager

@[expose] public section

/-!
# From bounds on every path to counting modes

The one-key game (`Proof/Transfer/SingleUser.lean`) counts the work of a run inside its game, and
its notion bounds the probability that the adversary wins with counts within the bounds. The proofs
establish security for adversaries whose queries are within the bounds on every path, in the game
without counts (`StronglyUnforgeableOnPaths`, `Proof/Transfer/OnPaths.lean`).
`Proof/Transfer/VerifierMode.lean` derives the first from the second, in the mode that counts the
adversary's own calls and the final verification.

The adversary is cut to the bounds: a query beyond a bound is not asked (`truncate`). The cut
adversary is within the bounds on every path. Under every fixed permutation, a run of the counted
game that the adversary wins with counts within the bounds is a run of the game without counts that
the cut adversary wins (`prEvent_countedGame_le_truncate`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Transfer

open Model Signing

variable {Seed PK SK M Sig : Type}

/-! ## Cutting an adversary to a budget -/

/-- The answer of a query that is not asked. -/
def idleAnswer : (t : (RandomPermutationOracles + (M →ₒ Option Sig)).Domain) →
    (RandomPermutationOracles + (M →ₒ Option Sig)).Range t
  | .inl (.inl _) => (0 : Fin _)
  | .inl (.inr _) => (Vector.replicate 25 0 : KeccakState)
  | .inr _ => (none : Option Sig)

/-- An adversary cut to `b₁` calls of `π` and `π⁻¹` and `b₂` signing requests: a query beyond a
budget is not asked, and the adversary goes on with `idleAnswer`. -/
def truncate {α : Type} (oa : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α) :
    ℕ → ℕ → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α :=
  OracleComp.construct (fun a _ _ ↦ pure a)
    (fun t _ next b₁ b₂ ↦
      if ownCalls t ≤ b₁ ∧ signingRequests t ≤ b₂ then
        liftM ((RandomPermutationOracles + (M →ₒ Option Sig)).query t) >>= fun u ↦
          next u (b₁ - ownCalls t) (b₂ - signingRequests t)
      else next (idleAnswer t) b₁ b₂) oa

theorem truncate_pure {α : Type} (a : α) (b₁ b₂ : ℕ) :
    truncate (pure a : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α) b₁ b₂ =
      pure a := rfl

theorem truncate_query_bind {α : Type} (t : (RandomPermutationOracles + (M →ₒ Option Sig)).Domain)
    (k : (RandomPermutationOracles + (M →ₒ Option Sig)).Range t →
      OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α) (b₁ b₂ : ℕ) :
    truncate (liftM ((RandomPermutationOracles + (M →ₒ Option Sig)).query t) >>= k) b₁ b₂ =
      if ownCalls t ≤ b₁ ∧ signingRequests t ≤ b₂ then
        liftM ((RandomPermutationOracles + (M →ₒ Option Sig)).query t) >>= fun u ↦
          truncate (k u) (b₁ - ownCalls t) (b₂ - signingRequests t)
      else truncate (k (idleAnswer t)) b₁ b₂ := by
  rw [truncate, OracleComp.construct_query_bind]
  rfl

/-- The cut adversary makes at most `b₁` calls of `π` and `π⁻¹` on every path. -/
theorem truncate_permutationCost {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α) (b₁ b₂ : ℕ) :
    QueryCostAtMost (truncate oa b₁ b₂) ownCalls b₁ := by
  induction oa using OracleComp.inductionOn generalizing b₁ b₂ with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncate_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h.1, fun u ↦ ih u _ _⟩
    · exact ih _ _ _

/-- The cut adversary makes at most `b₂` signing requests on every path. -/
theorem truncate_signingCost {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α) (b₁ b₂ : ℕ) :
    QueryCostAtMost (truncate oa b₁ b₂) signingRequests b₂ := by
  induction oa using OracleComp.inductionOn generalizing b₁ b₂ with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncate_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h.2, fun u ↦ ih u _ _⟩
    · exact ih _ _ _

/-! ## The counted run of an adversary -/

variable (scheme : SignatureScheme Seed PK SK M Sig) (sk : SK)

theorem countedRun_pure {α : Type} (a : α) (s : QueryLog (M →ₒ Option Sig) × QueryCounts) :
    (simulateQ (SingleUser.countedOracles scheme sk) (pure a)).run s = pure (a, s) := by
  simp

theorem countedRun_query_bind_inl {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α)
    (L : QueryLog (M →ₒ Option Sig)) (C : QueryCounts) :
    (simulateQ (SingleUser.countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + (M →ₒ Option Sig)).query (.inl t)) >>= k)).run (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦
        (simulateQ (SingleUser.countedOracles scheme sk) (k u)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [SingleUser.countedOracles]

theorem countedRun_query_bind_inr {α : Type} (m : M)
    (k : Option Sig → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α)
    (L : QueryLog (M →ₒ Option Sig)) (C : QueryCounts) :
    (simulateQ (SingleUser.countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + (M →ₒ Option Sig)).query (.inr m)) >>= k)).run (L, C) =
      withQueryCost permutationCallCost (scheme.sign sk m) >>= fun r ↦
        (simulateQ (SingleUser.countedOracles scheme sk) (k r.1)).run
          (L ++ [⟨m, r.1⟩],
            C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer r.2) := by
  simp [SingleUser.countedOracles]

/-! ## The counts -/

theorem counts_direct_direct (C : QueryCounts) (c : ℕ) :
    (C + QueryCounts.single .direct c) .direct = C .direct + c := by
  simp [QueryCounts.single]

theorem counts_direct_signingRequests (C : QueryCounts) (c : ℕ) :
    (C + QueryCounts.single .direct c) .signingRequests = C .signingRequests := by
  simp [QueryCounts.single]

theorem counts_sign_direct (C : QueryCounts) (n : ℕ) :
    (C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer n) .direct = C .direct := by
  simp [QueryCounts.single]

theorem counts_sign_signingRequests (C : QueryCounts) (n : ℕ) :
    (C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer n) .signingRequests =
      C .signingRequests + 1 := by
  simp [QueryCounts.single]

theorem counts_end_direct (C : QueryCounts) (a t b : ℕ) :
    (C + QueryCounts.single .keygen a + QueryCounts.single .targetSigningRequests t +
      QueryCounts.single .verifier b) .direct = C .direct := by
  simp [QueryCounts.single]

theorem counts_end_signingRequests (C : QueryCounts) (a t b : ℕ) :
    (C + QueryCounts.single .keygen a + QueryCounts.single .targetSigningRequests t +
      QueryCounts.single .verifier b) .signingRequests = C .signingRequests := by
  simp [QueryCounts.single]

/-! ## Under a fixed permutation -/

variable (σ : Equiv.Perm KeccakState)

/-- A computation after a counted one, against the same after the plain one. -/
theorem prEvent_withQueryCost_bind_le {α β γ : Type} (X : OracleComp RandomPermutationOracles α)
    (F : α × ℕ → OracleComp RandomPermutationOracles β)
    (G : α → OracleComp RandomPermutationOracles γ) (P : β → Prop) (Q : γ → Prop)
    (h : ∀ x n, Pr{let y ← simulateQ (permutationImpl σ) (F (x, n))}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (G x)}[Q y]) :
    Pr{let y ← simulateQ (permutationImpl σ) (withQueryCost permutationCallCost X >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (X >>= G)}[Q y] := by
  have hX : X >>= G = withQueryCost permutationCallCost X >>= fun r ↦ G r.1 := by
    conv_lhs => rw [← fst_map_withQueryCost permutationCallCost X, bind_map_left]
  rw [hX, simulateQ_bind, simulateQ_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r ↦ h r.1 r.2

/-- Once the counts of the adversary's phase are beyond the bounds `B₁` and `B₂`, they stay so: an
event that is null beyond the bounds is null. -/
theorem prEvent_countedRun_eq_zero {α γ : Type} (B₁ B₂ : ℕ)
    (F : α × (QueryLog (M →ₒ Option Sig) × QueryCounts) → OracleComp RandomPermutationOracles γ)
    (P : γ → Prop)
    (hF : ∀ x L C, ¬(C .direct ≤ B₁ ∧ C .signingRequests ≤ B₂) →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (oa : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α)
    (L : QueryLog (M →ₒ Option Sig)) (C : QueryCounts)
    (hC : ¬(C .direct ≤ B₁ ∧ C .signingRequests ≤ B₂)) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (SingleUser.countedOracles scheme sk) oa).run (L, C) >>= F)}[P y] = 0 := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    rw [countedRun_pure, pure_bind]
    exact hF a L C hC
  | query_bind t k ih =>
    rcases t with t | m
    · rw [countedRun_query_bind_inl, bind_assoc, simulateQ_bind]
      refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦
        (ih u _ _ ?_).le) bot_le
      rw [counts_direct_direct, counts_direct_signingRequests]
      exact fun h ↦ hC ⟨by omega, h.2⟩
    · rw [countedRun_query_bind_inr, bind_assoc, simulateQ_bind]
      refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun r _ ↦
        (ih r.1 _ _ ?_).le) bot_le
      rw [counts_sign_direct, counts_sign_signingRequests]
      exact fun h ↦ hC ⟨h.1, by omega⟩

/-- The counted run of an adversary with counts within `B₁` and `B₂`, against the plain run of the
adversary cut to what the bounds leave. -/
theorem prEvent_countedRun_le_truncate {α γ β : Type} (B₁ B₂ : ℕ)
    (F : α × (QueryLog (M →ₒ Option Sig) × QueryCounts) → OracleComp RandomPermutationOracles γ)
    (G : α × QueryLog (M →ₒ Option Sig) → OracleComp RandomPermutationOracles β)
    (P : γ → Prop) (Q : β → Prop)
    (hF : ∀ x L C, ¬(C .direct ≤ B₁ ∧ C .signingRequests ≤ B₂) →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (hFG : ∀ x L C, C .direct ≤ B₁ → C .signingRequests ≤ B₂ →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] ≤
        Pr{let y ← simulateQ (permutationImpl σ) (G (x, L))}[Q y])
    (oa : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α)
    (L : QueryLog (M →ₒ Option Sig)) (C : QueryCounts) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (SingleUser.countedOracles scheme sk) oa).run (L, C) >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          (phase (scheme.sign sk) (truncate oa (B₁ - C .direct) (B₂ - C .signingRequests)) >>= fun z ↦
            G (z.1, L ++ z.2))}[Q y] := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    by_cases hC : C .direct ≤ B₁ ∧ C .signingRequests ≤ B₂
    · rw [countedRun_pure, pure_bind, truncate_pure, phase_pure, pure_bind, List.append_nil]
      exact hFG a L C hC.1 hC.2
    · rw [prEvent_countedRun_eq_zero scheme sk σ B₁ B₂ F P hF _ L C hC]
      exact bot_le
  | query_bind t k ih =>
    by_cases hC : C .direct ≤ B₁ ∧ C .signingRequests ≤ B₂
    swap
    · rw [prEvent_countedRun_eq_zero scheme sk σ B₁ B₂ F P hF _ L C hC]
      exact bot_le
    rcases t with t | m
    · by_cases hc : permutationCallCost t ≤ B₁ - C .direct
      · rw [countedRun_query_bind_inl, bind_assoc, simulateQ_bind, truncate_query_bind,
          ite_eq_left ⟨hc, Nat.zero_le _⟩, phase_query_bind_inl, bind_assoc, simulateQ_bind]
        refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
        have := ih u L (C + QueryCounts.single .direct (permutationCallCost t))
        rw [counts_direct_direct, counts_direct_signingRequests] at this
        rw [show B₁ - C .direct - ownCalls
              (Sum.inl t : (RandomPermutationOracles + (M →ₒ Option Sig)).Domain) =
            B₁ - (C .direct + permutationCallCost t) from (Nat.sub_add_eq _ _ _).symm,
          show B₂ - C .signingRequests - signingRequests
              (Sum.inl t : (RandomPermutationOracles + (M →ₒ Option Sig)).Domain) =
            B₂ - C .signingRequests from Nat.sub_zero _]
        exact this
      · rw [countedRun_query_bind_inl, bind_assoc, simulateQ_bind]
        refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦
          (prEvent_countedRun_eq_zero scheme sk σ B₁ B₂ F P hF _ _ _ ?_).le) bot_le
        rw [counts_direct_direct, counts_direct_signingRequests]
        exact fun h ↦ hc (by omega)
    · by_cases hs : 1 ≤ B₂ - C .signingRequests
      · rw [countedRun_query_bind_inr, bind_assoc, truncate_query_bind,
          ite_eq_left ⟨Nat.zero_le _, hs⟩, phase_query_bind_inr, bind_assoc]
        refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun u n ↦ ?_
        have := ih u (L ++ [⟨m, u⟩])
          (C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer n)
        rw [counts_sign_direct, counts_sign_signingRequests] at this
        rw [bind_map_left]
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this
        rw [show B₁ - C .direct - ownCalls
              (Sum.inr m : (RandomPermutationOracles + (M →ₒ Option Sig)).Domain) =
            B₁ - C .direct from Nat.sub_zero _,
          show B₂ - C .signingRequests - signingRequests
              (Sum.inr m : (RandomPermutationOracles + (M →ₒ Option Sig)).Domain) =
            B₂ - (C .signingRequests + 1) from (Nat.sub_add_eq _ _ _).symm]
        exact this
      · rw [countedRun_query_bind_inr, bind_assoc, simulateQ_bind]
        refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ fun r _ ↦
          (prEvent_countedRun_eq_zero scheme sk σ B₁ B₂ F P hF _ _ _ ?_).le) bot_le
        rw [counts_sign_direct, counts_sign_signingRequests]
        exact fun h ↦ hs (by omega)

/-! ## The two games -/

section Games

variable [DecidableEq M] [DecidableEq Sig]

/-- The counted game after the adversary's phase: the verification, the winning condition and the
counts. -/
noncomputable def countedTail (pk : PK) (keygenCalls : ℕ)
    (z : (M × Sig) × (QueryLog (M →ₒ Option Sig) × QueryCounts)) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) :=
  withQueryCost permutationCallCost (scheme.verify pk z.1.1 z.1.2) >>= fun v ↦
    pure (v.1 && decide (¬∃ entry ∈ z.2.1, entry.1 = z.1.1 ∧ entry.2 = some z.1.2),
      z.2.2 + QueryCounts.single .keygen keygenCalls +
        QueryCounts.single .targetSigningRequests z.2.1.length +
        QueryCounts.single .verifier v.2)

/-- The game without counts after the adversary's phase. -/
def plainTail (pk : PK) (z : (M × Sig) × QueryLog (M →ₒ Option Sig)) :
    OracleComp RandomPermutationOracles Bool :=
  scheme.verify pk z.1.1 z.1.2 >>= fun v ↦
    pure (v && decide (¬∃ entry ∈ z.2, entry.1 = z.1.1 ∧ entry.2 = some z.1.2))

theorem forgeryGame_eq (adversary : PK →
    OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) (M × Sig)) :
    SingleUser.forgeryGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        withQueryCost permutationCallCost (scheme.generateKeys seed) >>= fun r ↦
          (simulateQ (SingleUser.countedOracles scheme r.1.2) (adversary r.1.1)).run ([], 0) >>=
            countedTail scheme r.1.1 r.2 := rfl

theorem plainForgeryGame_eq (adversary : PK →
    OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) (M × Sig)) :
    plainForgeryGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        scheme.generateKeys seed >>= fun keys ↦
          phase (scheme.sign keys.2) (adversary keys.1) >>= plainTail scheme keys.1 := rfl

/-- Under a fixed permutation: the counted game won with at most `q` calls and `N` signing requests
of the adversary, against the game without counts won by the adversary cut to `q` and `N`. -/
theorem prEvent_countedGame_le_truncate (adversary : PK →
    OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) (M × Sig)) (q N : ℕ) :
    Pr{let r ← simulateQ (permutationImpl σ) (SingleUser.forgeryGame scheme adversary)}[
        r.1 = true ∧ r.2 .direct ≤ q ∧ r.2 .signingRequests ≤ N] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (plainForgeryGame scheme fun pk ↦ truncate (adversary pk) q N)}[b = true] := by
  rw [forgeryGame_eq, plainForgeryGame_eq, simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun keys kc ↦ ?_
  have key := prEvent_countedRun_le_truncate scheme keys.2 σ q N
    (countedTail scheme keys.1 kc) (plainTail scheme keys.1)
    (fun r ↦ r.1 = true ∧ r.2 .direct ≤ q ∧ r.2 .signingRequests ≤ N) (fun b ↦ b = true) ?_ ?_
    (adversary keys.1) [] 0
  · simpa using key
  · intro x L C hC
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [countedTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    intro h
    exact hC (by simpa only [counts_end_direct, counts_end_signingRequests] using h.2)
  · intro x L C _ _
    refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun v n ↦ ?_
    simp only [simulateQ_pure]
    by_cases hb : (v && decide (¬∃ entry ∈ L, entry.1 = x.1 ∧ entry.2 = some x.2)) = true
    · refine (prEvent_le_one _).trans (le_of_eq
        (prEvent_eq_one_of_forall_mem_support _ _ fun b hb' ↦ ?_).symm)
      simp only [support_pure, Set.mem_singleton_iff] at hb'
      subst hb'
      exact hb
    · refine le_trans (le_of_eq ?_) bot_le
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
      simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact fun h ↦ hb h.1

end Games

end leanSphincs.Transfer

end
