module

public import Proof.Qrom.Assembly.TrialDec
public import Proof.Quantum.StaticWave.SectorCut

@[expose] public section

/-!
# Decompressed pages persist: sector cuts, calls off the page, clears of other messages

* `ecut_eq_iff`: a decompressed event `E` fixes a substate (`Sector.ecut E ρ = ρ`) iff the
  decompressed substate is supported in `E` (`DSupp E`); `cut_eq_iff` for the sector
  `Sector.cut A h`; `dsupp_ecut`: a further cut keeps every decompressed support.
* `dsupp_post_off`, `dsupp_run_charge_zero`, `dsupp_frame`: every call off the cells of an event
  (sponge/direct calls, reads, records, programs elsewhere), every local operation, and every run
  of zero charge on the programs of those cells keep the decompressed support.
* `dsupp_retain`: the `retain` of a set invariant off the cells keeps it; `secInvariant_clear`:
  the clear projection of a distinct message is such a set.
* `DRep`: the page of a transcript read from the `h` database only; `dsupp_rep_iff_drep`: equal to
  `Rep` on substates whose page cells are not hardwired.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete Coordinates _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

/-! ## Decompressed events as fixed points -/

section events

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype M] [DecidableEq M] {B : Type} [Fintype B] [DecidableEq B]

theorem one_kron_diag_eq (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] :
    (1 : Matrix B B ℂ) ⊗ₖ (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) =
      diagonal fun a : B × HwReg X Z M ↦ if a.2 ∈ E then 1 else 0 := by
  ext ⟨b, s⟩ ⟨b', t⟩
  rw [kroneckerMap_apply, diagonal_apply, diagonal_apply, Matrix.one_apply]
  by_cases hb : b = b'
  · subst hb
    by_cases hs : s = t
    · subst hs; simp
    · simp [hs]
  · simp [hb]

/-- The decompressed event of a substate, in the decompressed basis: a diagonal projection. -/
theorem dec_ecut (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (ρ : SubState (B × HwReg X Z M)) :
    dec B (Sector.ecut E ρ).matrix =
      MatrixMap.conj (diagonal fun a : B × HwReg X Z M ↦ if a.2 ∈ E then 1 else 0)
        (dec B ρ.matrix) := by
  have h : (1 : Matrix B B ℂ) ⊗ₖ hwDecProj E =
      ((1 : Matrix B B ℂ) ⊗ₖ compressReg X Z M) *
        (diagonal fun a : B × HwReg X Z M ↦ if a.2 ∈ E then 1 else 0) *
          ((1 : Matrix B B ℂ) ⊗ₖ compressReg X Z M) := by
    rw [← one_kron_diag_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
    rfl
  have hcc : ∀ σ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ,
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ compressReg X Z M)
        (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ compressReg X Z M) σ) = σ := fun σ ↦ by
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul,
      compressReg_mul_self, one_kronecker_one, MatrixMap.conj_one]
    rfl
  rw [Sector.ecut_matrix, h, dec, MatrixMap.amplifyLeft_conj, MatrixMap.conj_mul,
    MatrixMap.conj_mul, LinearMap.comp_apply, LinearMap.comp_apply, hcc]

/-- **A decompressed event fixes a substate iff the decompressed substate lies in it.** -/
theorem ecut_eq_iff (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (ρ : SubState (B × HwReg X Z M)) : Sector.ecut E ρ = ρ ↔ DSupp E ρ.matrix := by
  constructor
  · intro h
    have e := congrArg (fun σ : SubState (B × HwReg X Z M) ↦ dec B σ.matrix) h
    simp only [dec_ecut] at e
    unfold DSupp Supp
    rw [← e]
    refine QuerySupportedOn.conj (querySupportedOn_univ (fun a : B × HwReg X Z M ↦ a.2) _)
      fun a' a hK _ ↦ ?_
    by_cases ha : a' = a
    · subst ha
      by_contra hn
      rw [diagonal_apply_eq] at hK
      simp [hn] at hK
    · rw [diagonal_apply_ne _ ha] at hK
      exact absurd rfl hK
  · intro h
    refine SubState.ext ?_
    rw [← dec_dec (Sector.ecut E ρ).matrix, dec_ecut,
      QuerySupportedOn.conj_diagonal_eq_self (q := fun a : B × HwReg X Z M ↦ a.2)
        (fun a ha ↦ ite_eq_left ha) h, dec_dec]

/-- **The sector fixes a substate iff the decompressed substate lies in the sector set.** -/
theorem cut_eq_iff (A : Finset Z) (h : Z → X) (ρ : SubState (B × HwReg X Z M)) :
    Sector.cut A h ρ = ρ ↔ DSupp (Sector.secSet M A h) ρ.matrix :=
  ecut_eq_iff _ ρ

/-- A further decompressed cut keeps every decompressed support. -/
theorem dsupp_ecut (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] {G : Set (HwReg X Z M)}
    {ρ : SubState (B × HwReg X Z M)} (hρ : DSupp G ρ.matrix) :
    DSupp (G ∩ E) (Sector.ecut E ρ).matrix := by
  unfold DSupp Supp
  rw [dec_ecut]
  refine QuerySupportedOn.conj hρ fun a' a hK ha ↦ ?_
  by_cases he : a' = a
  · subst he
    refine ⟨ha, ?_⟩
    by_contra hn
    rw [diagonal_apply_eq] at hK
    simp [hn] at hK
  · rw [diagonal_apply_ne _ he] at hK
    exact absurd rfl hK

/-- **The `retain` of a set invariant off the cells of an event keeps its decompressed support.** -/
theorem dsupp_retain (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] {A : Finset Z}
    {F : DbReg X Z → Prop} (hF : Sector.OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1)
    {G : Set (B × HwReg X Z M)} (hG : Sector.SecInvariant A G) {ρ : SubState (B × HwReg X Z M)}
    (hρ : DSupp E ρ.matrix) : DSupp E (Cut.retain G ρ).matrix := by
  rw [← ecut_eq_iff] at hρ ⊢
  rw [← Sector.retain_ecut E hF hE hG ρ, hρ]

/-- Supports that do not look at the databases are the same in both bases. -/
theorem dsupp_iff_supp {G : Set (HwReg X Z M)} (hG : ∀ s s', s.2 = s'.2 → s ∈ G → s' ∈ G)
    (ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) : DSupp G ρ ↔ Supp G ρ := by
  have key : ∀ σ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ, Supp G σ → Supp G (dec B σ) := by
    intro σ hσ
    unfold dec
    rw [MatrixMap.amplifyLeft_conj]
    refine QuerySupportedOn.conj hσ fun a' a hK ha ↦ ?_
    obtain ⟨b', s'⟩ := a'
    obtain ⟨b, s⟩ := a
    obtain ⟨-, hK'⟩ := one_kronecker_ne_zero hK
    rw [compressReg, kroneckerMap_apply] at hK'
    refine hG s s' ?_ ha
    by_contra hne
    exact hK' (by rw [Matrix.one_apply_ne (Ne.symm hne), mul_zero])
  exact ⟨fun h ↦ by have := key _ h; rwa [dec_dec] at this, key ρ⟩

theorem dsupp_inter_iff {G G' : Set (HwReg X Z M)}
    {ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ} :
    DSupp (G ∩ G') ρ ↔ DSupp G ρ ∧ DSupp G' ρ :=
  ⟨fun h ↦ ⟨h.mono Set.inter_subset_left, h.mono Set.inter_subset_right⟩,
    fun h i j hij ↦ ⟨⟨(h.1 i j hij).1, (h.2 i j hij).1⟩, ⟨(h.1 i j hij).2, (h.2 i j hij).2⟩⟩⟩

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
/-- A `retain` only shrinks the compressed support. -/
theorem supp_retain_of {G : Set (HwReg X Z M)} (G' : Set (B × HwReg X Z M))
    {ρ : SubState (B × HwReg X Z M)} (hρ : Supp G ρ.matrix) : Supp G (Cut.retain G' ρ).matrix := by
  intro i j h
  change (MatrixMap.conj (setProj G') ρ.matrix) i j ≠ 0 at h
  rw [MatrixMap.conj_apply, setProj, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h
  exact hρ i j (fun h0 ↦ h (by rw [h0]; simp))

end events

/-! ## Calls and runs of the comparison runtime -/

section runtime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M)

/-- **Every call off the cells of an event keeps its decompressed support**: sponge (direct)
calls, reads, records, programs of other cells. -/
theorem dsupp_post_off (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)]
    {A : Finset Z} {F : DbReg X Z → Prop} (hF : Sector.OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1)
    {i : (recHwSpec X Z S M).Port} (hi : Sector.OffSector (Finset S × M) A i) {B : QReg}
    (E' : QReg) (ℓ : B ≃ (recHwSpec X Z S M).In i × E') (r : (recHwSpec X Z S M).Result i)
    {ρ : SubState (B × HwReg X Z (Finset S × M))} (hρ : DSupp E ρ.matrix) :
    DSupp E (((runtimeR (X := X) (Z := Z) m₀).queryStep i E' ℓ).post ρ r).matrix := by
  rw [← ecut_eq_iff] at hρ
  refine (ecut_eq_iff E _).mp ?_
  rw [← Sector.runtimeR_post_ecut m₀ E hF hE hi E' ℓ r ρ, hρ]

/-- **A run of zero charge keeps the decompressed support of an event**, when every port of zero
charge is off the cells of the event (e.g. `κ` charging the programs of those cells). -/
theorem dsupp_run_charge_zero (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)]
    {A : Finset Z} {F : DbReg X Z → Prop} (hF : Sector.OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1)
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → Sector.OffSector (Finset S × M) A i)
    {B C : QReg} {α : Type} (x : QComp (recHwSpec X Z S M) B C α)
    (hx : IFreeM.IsChargeBound x (portCharge κ) 0) (a : α)
    {ρ : SubState (B × HwReg X Z (Finset S × M))} (hρ : DSupp E ρ.matrix) :
    DSupp E (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).post ρ a).matrix := by
  rw [← ecut_eq_iff] at hρ
  have hm : MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) ρ.matrix = ρ.matrix := by
    have := congrArg SubState.matrix hρ
    rwa [Sector.ecut_matrix] at this
  refine (ecut_eq_iff E _).mp (SubState.ext ?_)
  change MatrixMap.conj ((1 : Matrix C C ℂ) ⊗ₖ hwDecProj E)
      (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).branch a ρ.matrix) =
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).branch a ρ.matrix
  have key := Sector.run₂_branch_conj_of_charge_zero LocalSig.Interp.instruments
    (runtimeR (X := X) (Z := Z) m₀) (hwDecProj E) κ
    (fun i hi r ↦ Sector.runtimeR_step_comm_hwDecProj m₀ E hF hE i (hκ i hi) r) x hx a ρ.matrix
  exact key.symm.trans (congrArg (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).branch a) hm)

end runtime

/-! ## Pages of transcripts -/

section pages

variable [Params] (A : PublicParameter) (d : PublicData) (msg : Message)


variable {S : Type} [Fintype S] [DecidableEq S] {B : Type} [Fintype B] [DecidableEq B]


end pages

/-! ## Direct calls and sectors -/

section direct

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M)

/-- **Direct (sponge) calls keep the decompressed support of every database event.** -/
theorem dsupp_post_direct (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)]
    {A : Finset Z} {F : DbReg X Z → Prop} (hF : Sector.OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1)
    (i : SpongePort) {B : QReg} (E' : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In (.inl (.inl (.inl i))) × E')
    (r : (recHwSpec X Z S M).Result (.inl (.inl (.inl i))))
    {ρ : SubState (B × HwReg X Z (Finset S × M))} (hρ : DSupp E ρ.matrix) :
    DSupp E (((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inl i))) E' ℓ).post ρ
      r).matrix :=
  dsupp_post_off m₀ E hF hE (i := .inl (.inl (.inl i))) trivial E' ℓ r hρ

/-- **A sector stays fixed by every call off its cells.** -/
theorem cut_post_off (A : Finset Z) (h : Z → X) {i : (recHwSpec X Z S M).Port}
    (hi : Sector.OffSector (Finset S × M) A i) {B : QReg} (E' : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E') (r : (recHwSpec X Z S M).Result i)
    {ρ : SubState (B × HwReg X Z (Finset S × M))} (hρ : Sector.cut A h ρ = ρ) :
    Sector.cut A h (((runtimeR (X := X) (Z := Z) m₀).queryStep i E' ℓ).post ρ r) =
      ((runtimeR (X := X) (Z := Z) m₀).queryStep i E' ℓ).post ρ r := by
  rw [← Sector.runtimeR_post_cut m₀ A h hi E' ℓ r ρ, hρ]

/-- **A sector stays fixed by every local operation (framed instrument).** -/
theorem cut_frame {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    {α : Type} (p : SubInstrument A' B' α) (a : α) (A : Finset Z) (h : Z → X)
    {ρ : SubState (A' × HwReg X Z (Finset S × M))} (hρ : Sector.cut A h ρ = ρ) :
    DSupp (Sector.secSet (Finset S × M) A h)
      ((p.frame (HwReg X Z (Finset S × M))).branch a ρ.matrix) :=
  dsupp_frame p a ((cut_eq_iff A h ρ).mp hρ)

end direct

end leanSphincs.QuantumGame.Qrom.Assembly.Trial
