module

public import Proof.Quantum.Sponge.Simulate
public import Proof.Quantum.Sponge.Assembly.Prep
public import Proof.Quantum.Sponge.Reads
public import Proof.Quantum.Sponge.Oracle
public import Proof.Quantum.Sponge.Keccak

@[expose] public section

/-!
# Collision and preimage resistance of the sponge in the QRPM

The end-to-end bounds of Corollaries 6.13 and 6.14 of Alagic, Carolan, Majenz and Tokat
(ePrint 2025/731), with explicit constants. A program `x` in the quantum random-permutation model
on `X × Z` makes at most `q` calls; at its leaf it names two nonempty messages of at most `l`
blocks (`qrpm_sponge_collision_le`), or one (`qrpm_sponge_preimage_le`). The `_permBadFrac`
versions keep the fraction of permutations that are not `PermGood π G`, for any `G`; at
Keccak-256 sizes they give `keccak256_qrpm_collision_le` and `keccak256_qrpm_preimage_le`.

1. Given `π`, `x` is simulated by the three random functions (`qrpmEvalDistMap_eq_simulate`).
2. The sponge is evaluated classically after the simulation, through reads of `h`, `k` and `k'`
   (`pairReads`); against fixed functions the reads return the hash and log `spongeReads`
   (`spongeEvalDistMap_withReads`, `logRun_spongeEvalM`).
3. The reads are recorded in the measured databases (`spongeEvalDistMap_withReads_le_heldBy`); a
   transcript held by the databases is a collision (preimage) in them
   (`collisionBad_of_isTranscript`), whose weight `eventWeight_spongeCompressedRuntime_le` bounds
   (`spongeEvalDistMap_le_of_reads`).
4. Averaging over `π` costs the fraction of bad permutations (`average_le`, `permBadFrac_le`).
-/

open Matrix MeasureTheory OracleSpec OracleComp
open scoped Kronecker ENNReal

universe u u₁ v₁

namespace Quantum.Sponge

open Quantum

/-! ## Answering a classical algorithm with fixed answers -/

section logRun

variable {ι : Type} {ospec : OracleSpec.{0, 0} ι} {β γ : Type}

/-- Run `oa`, answering each query `t` with `ans t`, and return the result with the log of the
queries and answers. -/
def logRun (ans : (t : ι) → ospec t) : OracleComp ospec β → β × QueryLog ospec :=
  OracleComp.construct (C := fun _ ↦ β × QueryLog ospec)
    (fun b ↦ (b, []))
    (fun t _ ih ↦ ((ih (ans t)).1, ⟨t, ans t⟩ :: (ih (ans t)).2))

variable (ans : (t : ι) → ospec t)

theorem logRun_pure (b : β) : logRun ans (pure b : OracleComp ospec β) = (b, []) :=
  rfl

theorem logRun_query_bind (t : ι) (k : ospec t → OracleComp ospec β) :
    logRun ans (liftM (ospec.query t) >>= k) =
      ((logRun ans (k (ans t))).1, ⟨t, ans t⟩ :: (logRun ans (k (ans t))).2) :=
  rfl

theorem logRun_query (t : ι) :
    logRun ans (liftM (ospec.query t) : OracleComp ospec (ospec t)) = (ans t, [⟨t, ans t⟩]) :=
  rfl

theorem logRun_bind (oa : OracleComp ospec β) (g : β → OracleComp ospec γ) :
    logRun ans (oa >>= g) =
      ((logRun ans (g (logRun ans oa).1)).1,
        (logRun ans oa).2 ++ (logRun ans (g (logRun ans oa).1)).2) := by
  induction oa using OracleComp.inductionOn with
  | pure b => rw [pure_bind]; rfl
  | query_bind t k ih =>
    rw [bind_assoc, logRun_query_bind, logRun_query_bind, ih]
    rfl

theorem logRun_map (oa : OracleComp ospec β) (f : β → γ) :
    logRun ans (f <$> oa) = (f (logRun ans oa).1, (logRun ans oa).2) := by
  rw [map_eq_bind_pure_comp, logRun_bind]
  simp [logRun_pure]

/-- The run with fixed answers is a transcript. -/
theorem isTranscript_logRun (oa : OracleComp ospec β) : IsTranscript oa (logRun ans oa) := by
  induction oa using OracleComp.inductionOn with
  | pure b => exact (isTranscript_pure b _).mpr rfl
  | query_bind t k ih => exact (isTranscript_query_bind t k _).mpr ⟨ans t, _, rfl, ih (ans t)⟩

/-- The log of the run with fixed answers holds these answers. -/
theorem logRun_consistent (oa : OracleComp ospec β) :
    ∀ e ∈ (logRun ans oa).2, ans e.1 = e.2 := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp [logRun_pure]
  | query_bind t k ih =>
    intro e he
    rw [logRun_query_bind, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih _ e he

/-- A transcript whose answers are those of `ans` is the run with the answers `ans`. -/
theorem eq_logRun_of_isTranscript {oa : OracleComp ospec β} {r : β × QueryLog ospec}
    (hr : IsTranscript oa r) (hc : ∀ e ∈ r.2, ans e.1 = e.2) : r = logRun ans oa := by
  induction oa using OracleComp.inductionOn generalizing r with
  | pure b => exact (isTranscript_pure b r).mp hr
  | query_bind t k ih =>
    obtain ⟨c, log, hlog, hk⟩ := (isTranscript_query_bind t k r).mp hr
    have hc0 : ans t = c := hc ⟨t, c⟩ (by simp [hlog])
    subst hc0
    have := ih (ans t) hk fun e he ↦ hc e (by simp [hlog, he])
    rw [logRun_query_bind, ← this]
    exact Prod.ext rfl hlog

theorem isTranscript_and_iff (oa : OracleComp ospec β) (r : β × QueryLog ospec) :
    (IsTranscript oa r ∧ ∀ e ∈ r.2, ans e.1 = e.2) ↔ r = logRun ans oa :=
  ⟨fun h ↦ eq_logRun_of_isTranscript ans h.1 h.2,
    by rintro rfl; exact ⟨isTranscript_logRun ans oa, logRun_consistent ans oa⟩⟩

end logRun

/-! ## The reads after a program, against a runtime that answers them deterministically -/

section branch

variable {ι : Type} {ospec : OracleSpec.{0, 0} ι} {β : Type} {spec : QuantumOracleSpec.{u₁, v₁}}
  (R : QuantumRuntime spec) {W : QReg → Type} {A : QReg}

/-- The branch of `withReads x rd oa` at a leaf: the branch of the logged reads after the branch of
`x`. -/
theorem branch_run_withReads_mk (x : QuantumComp LocalSig.instruments.{0} spec W A)
    (rd : (B : QReg) → QueryImpl ospec (QComp spec B B))
    (oa : (Σ u, W u) → OracleComp ospec β) (u : QReg) (w : W u) (r : β × QueryLog ospec) :
    (R.run .instruments (withReads x rd oa)).branch ⟨u, (w, r)⟩ =
      (R.run₂ .instruments (loggedReads (rd u) (oa ⟨u, w⟩))).branch r ∘ₗ
        (R.run .instruments x).branch ⟨u, w⟩ := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [withReads, QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply, LinearMap.comp_apply,
    tsum_eq_single ⟨u, w⟩ fun p hp ↦ ?_]
  · rw [QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply,
      tsum_eq_single (⟨u, ⟨rfl, r⟩⟩ : Σ v, QuantumComp₂.Leaf u (β × QueryLog ospec) v)
        fun l hl ↦ ?_]
    · rw [QuantumRuntime.run_pure]
      dsimp only
      rw [cast_eq, DSubInstrument.branch_ret_self, LinearMap.id_apply]
      rfl
    · obtain ⟨v, hv, r'⟩ := l
      obtain rfl : v = u := hv
      rw [QuantumRuntime.run_pure]
      dsimp only
      rw [cast_eq, DSubInstrument.branch_ret_of_ne, LinearMap.zero_apply]
      intro h
      have := (Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
      subst this
      exact hl rfl
  · obtain ⟨u', w'⟩ := p
    rw [QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply]
    refine (tsum_congr fun l ↦ ?_).trans tsum_zero
    obtain ⟨v, hv, r'⟩ := l
    obtain rfl : v = u' := hv
    rw [QuantumRuntime.run_pure]
    dsimp only
    rw [cast_eq, DSubInstrument.branch_ret_of_ne, LinearMap.zero_apply]
    intro h
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp h
    have := (Prod.ext_iff.mp (eq_of_heq hh)).1
    subst this
    exact hp rfl

/-- If the logged reads after the leaf `p` deterministically report `d p`, observing `withReads`
is observing `x` together with `d`. -/
theorem evalDistMap_withReads_of_branch {γ : Type*} [MeasurableSpace γ]
    (x : QuantumComp LocalSig.instruments.{0} spec W A)
    (rd : (B : QReg) → QueryImpl ospec (QComp spec B B))
    (oa : (Σ u, W u) → OracleComp ospec β) (d : (Σ u, W u) → β × QueryLog ospec)
    (hd : ∀ u w, (R.run₂ .instruments (loggedReads (rd u) (oa ⟨u, w⟩))).branch (d ⟨u, w⟩) =
      LinearMap.id)
    (hd₀ : ∀ u w r, r ≠ d ⟨u, w⟩ →
      (R.run₂ .instruments (loggedReads (rd u) (oa ⟨u, w⟩))).branch r = 0)
    (ρ : SubState A) (g : (Σ u, W u × β × QueryLog ospec) → γ) :
    R.evalDistMap .instruments (withReads x rd oa) ρ g =
      R.evalDistMap .instruments x ρ fun p ↦ g ⟨p.1, p.2, d p⟩ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hs,
    tsum_sigma', tsum_sigma']
  refine tsum_congr fun u ↦ ?_
  rw [tsum_prod']
  refine tsum_congr fun w ↦ ?_
  rw [tsum_eq_single (d ⟨u, w⟩) fun r hr ↦ ?_]
  · simp [branch_run_withReads_mk, hd]
  · simp [branch_run_withReads_mk, hd₀ u w r hr]

end branch

/-! ## The oracles of fixed functions answer the reads -/

section fixed

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

/-- The oracles of fixed functions `t = (h, k, k')` as an emulated oracle on a trivial private
register. -/
@[reducible]
noncomputable def fnOracle (t : (Z → X) × (X → Z) × (X → Z)) :
    EmulatedOracle SpongePort (spongeIn X Z) where
  S := QReg.of Unit
  init := SubState.basis ()
  U
    | .h => basisMatrix (Prod.map (oracleEquiv t.1) (id : Unit → Unit))
    | .k => basisMatrix (Prod.map (oracleEquiv t.2.1) (id : Unit → Unit))
    | .k' => basisMatrix (Prod.map (oracleEquiv t.2.2) (id : Unit → Unit))
  unitary
    | .h => mem_unitaryGroup_iff'.mpr (conjTranspose_basisMatrix_mul_self
        ((oracleEquiv t.1).injective.prodMap Function.injective_id))
    | .k => mem_unitaryGroup_iff'.mpr (conjTranspose_basisMatrix_mul_self
        ((oracleEquiv t.2.1).injective.prodMap Function.injective_id))
    | .k' => mem_unitaryGroup_iff'.mpr (conjTranspose_basisMatrix_mul_self
        ((oracleEquiv t.2.2).injective.prodMap Function.injective_id))

/-- The runtime of `fnOracle t`, for programs over `spongeSpec X Z`. -/
@[reducible]
noncomputable def fnRuntime (t : (Z → X) × (X → Z) × (X → Z)) : QuantumRuntime (spongeSpec X Z) :=
  (fnOracle t).toRuntime

theorem spongeFnRuntime_eq_fnRuntime (t : (Z → X) × (X → Z) × (X → Z)) :
    spongeFnRuntime t.1 t.2.1 t.2.2 = fnRuntime t := by
  refine congrArg (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())) (funext fun i ↦ ?_)
  cases i <;> exact DSubInstrument.ext (funext fun _ ↦ branch_frame_oracleQuery _ Unit)

omit [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] in
/-- Kraus maps of a `0`/`1` multiple of the identity. -/
theorem conj_one_kronecker_diagonal_ite {B T : Type} [Fintype B] [DecidableEq B] [Fintype T]
    [DecidableEq T] (P : Prop) [Decidable P] :
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun _ : T ↦ if P then (1 : ℂ) else 0) =
      if P then LinearMap.id else 0 := by
  by_cases hP : P
  · simp only [hP, ite_true, diagonal_one, one_kronecker_one, MatrixMap.conj_one]
  · simp only [hP, ite_false, diagonal_zero, kronecker_zero, MatrixMap.conj_zero]

omit [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] in
/-- The sum of the branches of a basis call whose blocks select one output `o0`. -/
theorem sum_ite_conj_block {B T M Y : Type} [Fintype B] [DecidableEq B] [Fintype T]
    [DecidableEq T] [Fintype M] [DecidableEq M] [DecidableEq Y] (read : M → Y) (o0 : M) (c : Y)
    (blk : M → Matrix T T ℂ) (hblk : ∀ o, blk o = if o = o0 then 1 else 0) :
    (∑ o, if read o = c then MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ blk o) else 0) =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ diagonal fun _ : T ↦ if read o0 = c then 1 else 0) := by
  rw [Finset.sum_eq_single o0 (fun o _ ho ↦ by simp [hblk, ho, MatrixMap.conj_zero])
    (fun h ↦ absurd (Finset.mem_univ o0) h), conj_one_kronecker_diagonal_ite]
  by_cases hc : read o0 = c <;> simp [hc, hblk, MatrixMap.conj_one]

/-- Against fixed functions, a classical read reporting `c` is the identity when `c` is the
answer, and zero otherwise. -/
theorem branch_run₂_spongeReadImpl_fn (t : (Z → X) × (X → Z) × (X → Z)) (B : QReg)
    (q : SpongeQuery X Z) (c : spongeOSpec X Z q) :
    ((fnRuntime t).run₂ .instruments (spongeReadImpl X Z B q)).branch c =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        readProjector (fun _ : (fnRuntime t).D ↦ spongeAns t) q c) := by
  cases q with
  | h z =>
    change ((fnOracle t).toRuntime.run₂ .instruments
      (QComp.callBasis (spec := uSpec SpongePort (spongeIn X Z)) .h B (z, (0 : X))
        fun o _ ↦ o.2)).branch c = _
    rw [EmulatedOracle.branch_run₂_callBasis]
    refine (sum_ite_conj_block (fun o : Z × X ↦ o.2) (z, t.1 z) c _ fun o ↦ ?_).trans rfl
    ext d d'
    obtain rfl : d = d' := Subsingleton.elim _ _
    by_cases ho : o = (z, t.1 z) <;> simp [ho, EmulatedOracle.block_apply, oracleEquiv_apply]
  | k x =>
    change ((fnOracle t).toRuntime.run₂ .instruments
      (QComp.callBasis (spec := uSpec SpongePort (spongeIn X Z)) .k B (x, (0 : Z))
        fun o _ ↦ o.2)).branch c = _
    rw [EmulatedOracle.branch_run₂_callBasis]
    refine (sum_ite_conj_block (fun o : X × Z ↦ o.2) (x, t.2.1 x) c _ fun o ↦ ?_).trans rfl
    ext d d'
    obtain rfl : d = d' := Subsingleton.elim _ _
    by_cases ho : o = (x, t.2.1 x) <;> simp [ho, EmulatedOracle.block_apply, oracleEquiv_apply]
  | k' x =>
    change ((fnOracle t).toRuntime.run₂ .instruments
      (QComp.callBasis (spec := uSpec SpongePort (spongeIn X Z)) .k' B (x, (0 : Z))
        fun o _ ↦ o.2)).branch c = _
    rw [EmulatedOracle.branch_run₂_callBasis]
    refine (sum_ite_conj_block (fun o : X × Z ↦ o.2) (x, t.2.2 x) c _ fun o ↦ ?_).trans rfl
    ext d d'
    obtain rfl : d = d' := Subsingleton.elim _ _
    by_cases ho : o = (x, t.2.2 x) <;> simp [ho, EmulatedOracle.block_apply, oracleEquiv_apply]

/-- Against fixed functions, the logged reads of `oa` report their run with the functions'
answers. -/
theorem branch_run₂_loggedReads_fn_self {β : Type} (t : (Z → X) × (X → Z) × (X → Z))
    (B : QReg) (oa : OracleComp (spongeOSpec X Z) β) :
    ((fnRuntime t).run₂ .instruments (loggedReads (spongeReadImpl X Z B) oa)).branch
      (logRun (spongeAns t) oa) = LinearMap.id := by
  rw [branch_run₂_loggedReads (fnRuntime t) (fun _ ↦ spongeAns t) (spongeReadImpl X Z)
    (branch_run₂_spongeReadImpl_fn t) B oa _, ite_eq_left (isTranscript_logRun _ oa),
    logProjector, conj_one_kronecker_diagonal_ite, ite_eq_left (logRun_consistent _ oa)]

/-- Against fixed functions, the logged reads of `oa` report nothing but their run with the
functions' answers. -/
theorem branch_run₂_loggedReads_fn_of_ne {β : Type} (t : (Z → X) × (X → Z) × (X → Z))
    (B : QReg) (oa : OracleComp (spongeOSpec X Z) β) {r : β × QueryLog (spongeOSpec X Z)}
    (hr : r ≠ logRun (spongeAns t) oa) :
    ((fnRuntime t).run₂ .instruments (loggedReads (spongeReadImpl X Z B) oa)).branch r = 0 := by
  rw [branch_run₂_loggedReads (fnRuntime t) (fun _ ↦ spongeAns t) (spongeReadImpl X Z)
    (branch_run₂_spongeReadImpl_fn t) B oa r]
  by_cases h₁ : IsTranscript oa r
  · rw [ite_eq_left h₁, logProjector, conj_one_kronecker_diagonal_ite,
      ite_eq_right fun h₂ ↦ hr ((isTranscript_and_iff _ oa r).mp ⟨h₁, h₂⟩)]
  · rw [ite_eq_right h₁]

/-- **Reads of fixed functions.** With uniform `(h, k, k')`, observing the program followed by
classical reads is observing the program together with the run of the reads answered by the
functions. -/
theorem spongeEvalDistMap_withReads {W : QReg → Type} {A : QReg} {β : Type} {γ : Type*}
    [MeasurableSpace γ] (x : QuantumComp LocalSig.instruments.{0} (spongeSpec X Z) W A)
    (oa : (Σ u, W u) → OracleComp (spongeOSpec X Z) β) (ρ : SubState A)
    (g : (Σ u, W u × β × QueryLog (spongeOSpec X Z)) → γ) :
    spongeEvalDistMap .instruments (withReads x (spongeReadImpl X Z) oa) ρ (fun _ ↦ g) =
      spongeEvalDistMap .instruments x ρ fun t p ↦ g ⟨p.1, p.2, logRun (spongeAns t) (oa p)⟩ := by
  rw [spongeEvalDistMap_eq_sum, spongeEvalDistMap_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [spongeFnRuntime_eq_fnRuntime]
  exact evalDistMap_withReads_of_branch (fnRuntime t) x _ oa _
    (fun u _ ↦ branch_run₂_loggedReads_fn_self t u _)
    (fun u _ _ hr ↦ branch_run₂_loggedReads_fn_of_ne t u _ hr) ρ g

end fixed

/-! ## The joint law of a database event is its weight -/

section joint

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, u₁}} {W : QReg → Type} {A : QReg}

/-- The joint law of an event grows with the event. -/
theorem jointLaw_true_mono (R : QuantumRuntime spec) {L : LocalSig} (I : L.Interp)
    (x : QuantumComp L spec W A) (ρ : SubState A) {f g : (Σ u, W u) → R.D → Bool}
    (h : ∀ p d, f p d = true → g p d = true) :
    jointLaw R I x ρ f {true} ≤ jointLaw R I x ρ g {true} := by
  simp only [jointLaw, Measure.sum_apply _ (measurableSet_singleton true),
    DSubInstrument.outcomeMeasure_map, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true), smul_eq_mul]
  refine tsum_le_tsum fun p ↦ tsum_le_tsum fun d ↦ ?_
  gcongr
  by_cases hf : f p d = true
  · simp [hf, h p d hf]
  · simp [Bool.eq_false_iff.mpr hf]

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

/-- The joint law of "the measured databases lie in `S`" is the weight of `dbsProjector S`. -/
theorem jointLaw_dbs_eq_eventWeight (S : Set (Dbs X Z)) [DecidablePred (· ∈ S)] {L : LocalSig}
    (I : L.Interp) (x : QuantumComp L (spongeSpec X Z) W A) (ρ : SubState A) :
    jointLaw (spongeCompressedRuntime X Z) I x ρ (fun _ D ↦ decide (D.toDbs ∈ S)) {true} =
      (spongeCompressedRuntime X Z).eventWeight I (dbsProjector S) x
        (ρ.matrix ⊗ₖ (spongeCompressedRuntime X Z).init.matrix) := by
  rw [jointLaw_apply_true, QuantumRuntime.eventWeight]
  refine tsum_congr fun p ↦ ?_
  have hq := isStarProjection_labelProjector (α := ℂ) (fun D : DbReg X Z ↦ decide (D.toDbs ∈ S))
    true
  have hs : (dbsProjector S)ᴴ = dbsProjector S := hq.isSelfAdjoint.star_eq
  have hi : dbsProjector S * dbsProjector S = dbsProjector S := hq.isIdempotentElem.eq
  have hK : ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ dbsProjector S)ᴴ * ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ
      dbsProjector S) = (1 : Matrix p.1 p.1 ℂ) ⊗ₖ dbsProjector S := by
    rw [conjTranspose_kronecker, conjTranspose_one, hs, ← mul_kronecker_mul, Matrix.one_mul, hi]
  rw [MatrixMap.trace_conj_apply, hK]
  rfl

end joint

/-! ## Budgets -/

/-- A per-port budget gives the total budget of its sum. -/
theorem QuantumComp.isTotalQueryBound_of_isQueryBound {L : LocalSig.{u, u₁}}
    {s : QuantumOracleSpec.{u₁, v₁}} [Fintype s.Port] [DecidableEq s.Port] {W : QReg → Type}
    {A : QReg} {x : QuantumComp L s W A} {b : s.Port → ℕ} (hx : x.IsQueryBound b) :
    x.IsTotalQueryBound (∑ i, b i) := by
  induction x using QuantumComp.inductionOn generalizing b with
  | pure _ _ => exact QuantumComp.isTotalQueryBound_pure _ _
  | primBind _ o k ih =>
    rw [QuantumComp.isTotalQueryBound_primBind_iff]
    exact fun r ↦ ih r fun i ↦ (QuantumComp.isQueryBoundAt_primBind_iff o k i _).mp (hx i) r
  | queryBind _ j E ℓ k ih =>
    rw [QuantumComp.isTotalQueryBound_queryBind_iff]
    have hj := ((QuantumComp.isQueryBoundAt_queryBind_iff j E ℓ k j (b j)).mp (hx j)).1 rfl
    have hsum : ∑ i, b i = b j + ∑ i ∈ Finset.univ.erase j, b i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    refine ⟨by omega, fun r ↦ ?_⟩
    have hb : (k r).IsQueryBound (Function.update b j (b j - 1)) := by
      intro i
      by_cases hi : j = i
      · subst hi
        rw [Function.update_self]
        exact hj.2 r
      · rw [Function.update_of_ne (Ne.symm hi)]
        exact ((QuantumComp.isQueryBoundAt_queryBind_iff j E ℓ k i (b i)).mp (hx i)).2 hi r
    refine (ih r hb).mono (le_of_eq ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
    omega

section reads

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] (π : Equiv.Perm (X × Z))

/-- A classical read of `h`. -/
def readHQ (z : Z) : OracleComp (spongeOSpec X Z) X :=
  liftM ((spongeOSpec X Z).query (.h z))

/-- A classical read of `k`. -/
def readKQ (x : X) : OracleComp (spongeOSpec X Z) Z :=
  liftM ((spongeOSpec X Z).query (.k x))

/-- A classical read of `k'`. -/
def readK'Q (x : X) : OracleComp (spongeOSpec X Z) Z :=
  liftM ((spongeOSpec X Z).query (.k' x))

/-- The sponge's evaluation of two messages through classical reads. -/
def pairReads (mm : List X × List X) : OracleComp (spongeOSpec X Z) (X × X) := do
  let a ← spongeEvalM π readHQ readKQ readK'Q mm.1
  let b ← spongeEvalM π readHQ readKQ readK'Q mm.2
  pure (a, b)

theorem isQueryBoundP_evalRoundM (s : X × Z) (b : X) (i : SpongePort) :
    IsQueryBoundP (evalRoundM π readHQ readKQ readK'Q s b) (fun q ↦ q.port = i) 1 := by
  cases i <;> simp [evalRoundM, readHQ, readKQ, readK'Q, SpongeQuery.port]

theorem isQueryBoundP_spongeEvalM (m : List X) (i : SpongePort) :
    IsQueryBoundP (spongeEvalM π readHQ readKQ readK'Q m) (fun q ↦ q.port = i) m.length := by
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  suffices h : ∀ s, IsQueryBoundP (m.foldlM (evalRoundM π readHQ readKQ readK'Q) s)
      (fun q ↦ q.port = i) m.length from h _
  induction m with
  | nil => exact fun s ↦ isQueryBoundP_pure _ _ _
  | cons b m ih =>
    intro s
    rw [List.foldlM_cons]
    exact (isQueryBoundP_bind (isQueryBoundP_evalRoundM π s b i) fun s' _ ↦ ih s').mono
      (by simp [Nat.add_comm])

theorem isQueryBoundP_pairReads (mm : List X × List X) (i : SpongePort) :
    IsQueryBoundP (pairReads π mm) (fun q ↦ q.port = i) (mm.1.length + mm.2.length) :=
  (isQueryBoundP_bind (isQueryBoundP_spongeEvalM π mm.1 i) fun _ _ ↦
    isQueryBoundP_bind (isQueryBoundP_spongeEvalM π mm.2 i) fun _ _ ↦
      isQueryBoundP_pure _ _ 0).mono (by simp)

variable (t : (Z → X) × (X → Z) × (X → Z))


variable {Y : Type} {out : X → Y}


end reads

/-! ## The bound for a fixed permutation -/

section fixedPerm

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

/-- Observations of programs over the three functions are subprobabilities. -/
theorem spongeEvalDistMap_apply_le_one {L : LocalSig} {W : QReg → Type*} {A : QReg} {β : Type*}
    [MeasurableSpace β] (I : L.Interp) (x : QuantumComp L (spongeSpec X Z) W A) (ρ : SubState A)
    (f : (Z → X) × (X → Z) × (X → Z) → (Σ u, W u) → β) (s : Set β) :
    spongeEvalDistMap I x ρ f s ≤ 1 := by
  let : MeasurableSpace (Σ u, W u) := ⊤
  have h (t : (Z → X) × (X → Z) × (X → Z)) :
      (spongeFnRuntime t.1 t.2.1 t.2.2).evalDistMap I x ρ (f t) s ≤ 1 :=
    calc _ ≤ (spongeFnRuntime t.1 t.2.1 t.2.2).evalDistMap I x ρ (f t) Set.univ :=
          measure_mono (Set.subset_univ s)
      _ = (spongeFnRuntime t.1 t.2.1 t.2.2).evalDistMap I x ρ (fun p ↦ p) Set.univ := by
          rw [QuantumRuntime.evalDistMap_apply_univ, QuantumRuntime.evalDistMap_apply_univ]
      _ ≤ 1 := DSubInstrument.outcomeMeasure_apply_univ_le_one _ _
  rw [spongeEvalDistMap_eq_sum, smul_apply, smul_eq_mul, FunLike.coe_sum,
    Finset.sum_apply]
  calc _ ≤ (Fintype.card ((Z → X) × (X → Z) × (X → Z)) : ℝ≥0∞)⁻¹ *
        ∑ _t : (Z → X) × (X → Z) × (X → Z), (1 : ℝ≥0∞) := by
        gcongr with t
        exact h t
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _)]


end fixedPerm

/-! ## The end theorems -/

section main

variable {X Z Y : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

variable (X Z) in
/-- The fraction of the permutations of `X × Z` that are not `PermGood π G`. -/
noncomputable def permBadFrac (G : ℕ) : ℝ≥0∞ :=
  ((Finset.univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬PermGood π G).card : ℝ≥0∞) /
    Fintype.card (Equiv.Perm (X × Z))

variable (X Z) in
/-- The bound of `prob_not_permGood_le` on `permBadFrac X Z (3 s)`. -/
noncomputable def permBadBound (s : ℕ) : ℝ :=
  (Fintype.card X : ℝ) ^ 2 * (Fintype.card Z).choose s *
      ((Fintype.card Z : ℝ) / (Fintype.card X * Fintype.card Z)) ^ s +
    (Fintype.card X : ℝ) ^ 2 * Fintype.card Z * (Fintype.card Z).choose s *
      ((Fintype.card Z : ℝ) / (Fintype.card X * Fintype.card Z - 2 * s)) ^ s

omit [AddCommGroup X] in
theorem permBadFrac_le {s : ℕ} (hs : 2 * s < Fintype.card X * Fintype.card Z) :
    permBadFrac X Z (3 * s) ≤ ENNReal.ofReal (permBadBound X Z s) := by
  rw [permBadFrac, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card _),
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  exact ENNReal.ofReal_le_ofReal (prob_not_permGood_le hs)


end main

/-! ## Keccak-256 -/

section Keccak

/-- At the concrete Keccak-256 types, `permBadFrac` with `G = 18` is at most `2^-777`. -/
theorem keccak256_permBadFrac_le :
    permBadFrac KeccakRate KeccakCapacity 18 ≤ ENNReal.ofReal (1 / 2 ^ 777) := by
  rw [permBadFrac, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card _),
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  exact ENNReal.ofReal_le_ofReal keccak256_prob_not_permGood


end Keccak

end Quantum.Sponge

end
