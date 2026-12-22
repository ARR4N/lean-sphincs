module

public import Proof.Qrom.Assembly.TrialKeep
public import Proof.Quantum.StaticWave.TotalDB

@[expose] public section

/-!
# The stable book survives local operations, direct calls and clears of fresh messages

`Staged.Stable` (the hardware, no decompressed `⊥`, the fixed trial sector and the pages already
read) is preserved by

* **local operations** (`stable_prim`): the framed instruments of `Cut.Rules.prim`;
* **direct calls** (`stable_direct`, `stable_accessed`): the sponge calls of `Cut.Rules.oracle`
  (`Cut.accessed`);
* **the clear of a message not yet paged** (`stable_retain`): the pages by `dsupp_retain_cls`
  (no assumption that their cells are unhardwired), no `⊥` by `TotalDB.decNoBot_retain`, the
  sector by `Trial.dsupp_retain`.

Generic facts (namespace `Trial`):

* `dsupp_dframe`, `dsupp_post_sponge`: a framed instrument and a sponge call keep every
  decompressed support (a sponge call commutes with every decompressed projector);
* `keepsOff_hwDecProj_cls`, `dsupp_retain_cls`: a decompressed event depending on the cells `A`
  of `h` and on the classical data (such as `Rep`, which reads hardwired values) is local off
  `A`, so the `retain` of a set invariant off `A` keeps its decompressed support.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete Coordinates _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

section generic

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype M] [DecidableEq M]

/-- **A framed instrument keeps every decompressed support.** -/
theorem dsupp_dframe {A : Type} [Fintype A] [DecidableEq A] {ι : Type} {B : ι → Type}
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (d : DSubInstrument A ι B) (i : ι)
    {G : Set (HwReg X Z M)} {σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (h : DSupp G σ) : DSupp G ((d.frame (HwReg X Z M)).branch i σ) := by
  unfold DSupp dec
  erw [DSubInstrument.branch_frame_apply]
  rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp_amplifyLeft, LinearMap.comp_apply]
  exact QuerySupportedOn.amplify_snd (q := fun s : HwReg X Z M ↦ s) h _

/-- The decompressed projector of a classical value is diagonal. -/
theorem hwDecProj_cls_eq (b : Hw X Z × M) :
    hwDecProj {s : HwReg X Z M | s.2 = b} =
      diagonal fun s : HwReg X Z M ↦ if s.2 = b then (1 : ℂ) else 0 := by
  have hd : (diagonal fun s : HwReg X Z M ↦ if s.2 = b then (1 : ℂ) else 0) =
      (1 : Matrix (DbReg X Z) (DbReg X Z) ℂ) ⊗ₖ
        diagonal fun c : Hw X Z × M ↦ if c = b then (1 : ℂ) else 0 :=
    (one_kron_diagonal_snd (fun c : Hw X Z × M ↦ if c = b then (1 : ℂ) else 0)).symm
  show compressReg X Z M * (diagonal fun s : HwReg X Z M ↦ if s.2 = b then (1 : ℂ) else 0) *
    compressReg X Z M = _
  rw [hd, compressReg, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    compressDbs_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- An identity-framed diagonal operator keeps the register off every set of cells. -/
theorem keepsOff_one_kron_diagonal {n : Type} [Fintype n] [DecidableEq n] (A : Finset Z)
    (g : HwReg X Z M → ℂ) : Sector.KeepsOff A ((1 : Matrix n n ℂ) ⊗ₖ diagonal g) := by
  rintro ⟨p, s⟩ ⟨q, t⟩ hab
  obtain ⟨hpq, hst⟩ := one_kronecker_ne_zero hab
  have hst' : s = t := by
    by_contra hne
    exact hst (diagonal_apply_ne _ hne)
  subst hpq
  subst hst'
  exact ⟨rfl, fun _ _ ↦ rfl, rfl, rfl⟩

/-- **Locality of a decompressed event on the cells `A` of `h` and the classical data.** -/
theorem keepsOff_hwDecProj_cls {n : Type} [Fintype n] [DecidableEq n] {A : Finset Z}
    {F : Hw X Z × M → DbReg X Z → Prop} (hF : ∀ b, Sector.OnA A (F b))
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.2 s.1) :
    Sector.KeepsOff A ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) := by
  classical
  have hdiag : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) =
      ∑ b : Hw X Z × M, (1 : ℂ) • diagonal fun s : HwReg X Z M ↦
        if s ∈ {s : HwReg X Z M | s ∈ {s : HwReg X Z M | F b s.1} ∧
          s ∈ {s : HwReg X Z M | s.2 = b}} then (1 : ℂ) else 0 := by
    ext s s'
    rw [Matrix.sum_apply]
    by_cases hss : s = s'
    · subst hss
      simp only [Matrix.smul_apply, diagonal_apply_eq, one_smul]
      rw [Finset.sum_eq_single s.2]
      · by_cases hs : s ∈ E
        · simp [hs, (hE s).mp hs]
        · have hn : ¬ F s.2 s.1 := fun h ↦ hs ((hE s).mpr h)
          simp [hs, hn]
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [diagonal_apply_ne _ hss]
      refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
      rw [Matrix.smul_apply, diagonal_apply_ne _ hss, smul_zero]
  have hsum : hwDecProj E = ∑ b : Hw X Z × M, (1 : ℂ) •
      (hwDecProj {s : HwReg X Z M | F b s.1} * hwDecProj {s : HwReg X Z M | s.2 = b}) := by
    rw [hwDecProj, hdiag, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Sector.hwDecProj_mul_hwDecProj _ _
      {s : HwReg X Z M | s ∈ {s : HwReg X Z M | F b s.1} ∧ s ∈ {s : HwReg X Z M | s.2 = b}}
      fun _ ↦ Iff.rfl]
    rfl
  rw [hsum]
  refine Sector.KeepsOffR.one_kron (Sector.keepsOffR_sum _ _ _ fun b _ ↦
    Sector.keepsOffR_of_keepsOff ?_)
  rw [Triple.one_kron_mul, hwDecProj_cls_eq]
  exact (Sector.keepsOff_hwDecProj_onA (hF b) _ fun _ ↦ Iff.rfl).mul
    (keepsOff_one_kron_diagonal A _)

/-- **The projector of a set invariant off `A` commutes with a decompressed event on the cells
`A` and the classical data.** -/
theorem setProj_mul_hwDecProj_cls {n : Type} [Fintype n] [DecidableEq n] {A : Finset Z}
    {F : Hw X Z × M → DbReg X Z → Prop} (hF : ∀ b, Sector.OnA A (F b))
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.2 s.1)
    {G : Set (n × HwReg X Z M)} (hG : Sector.SecInvariant A G) :
    setProj G * ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) =
      ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) * setProj G := by
  refine Sector.diagonal_mul_of_keepsOff (keepsOff_hwDecProj_cls hF E hE) _ fun a b hab ↦ ?_
  by_cases ha : a ∈ G
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ((hG a b hab).mp ha)]
    rfl
  · rw [Set.indicator_of_notMem ha,
      Set.indicator_of_notMem fun hb ↦ ha ((hG a b hab).mpr hb)]

/-- **The `retain` of a set invariant off `A` keeps the decompressed support of an event on the
cells `A` and the classical data.** -/
theorem dsupp_retain_cls {B : Type} [Fintype B] [DecidableEq B] {A : Finset Z}
    {F : Hw X Z × M → DbReg X Z → Prop} (hF : ∀ b, Sector.OnA A (F b))
    (E : Set (HwReg X Z M)) (hE : ∀ s, s ∈ E ↔ F s.2 s.1)
    {G : Set (B × HwReg X Z M)} (hG : Sector.SecInvariant A G) {ρ : SubState (B × HwReg X Z M)}
    (hρ : DSupp E ρ.matrix) : DSupp E (Cut.retain G ρ).matrix := by
  classical
  rw [← ecut_eq_iff] at hρ ⊢
  have hc : Cut.retain G (Sector.ecut E ρ) = Sector.ecut E (Cut.retain G ρ) := by
    refine SubState.ext ?_
    show MatrixMap.conj (setProj G) (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E)
      ρ.matrix) = MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E)
        (MatrixMap.conj (setProj G) ρ.matrix)
    rw [← LinearMap.comp_apply (MatrixMap.conj (setProj G)), ← MatrixMap.conj_mul,
      setProj_mul_hwDecProj_cls hF E hE hG, MatrixMap.conj_mul, LinearMap.comp_apply]
  rw [← hc, hρ]

/-- Decompressed support without `⊥` is `TotalDB.DecNoBot`. -/
theorem dsupp_noBot_iff {B : Type} [Fintype B] [DecidableEq B]
    (ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) :
    DSupp {s : HwReg X Z M | NoBotDb s.1} ρ ↔ TotalDB.DecNoBot ρ := by
  unfold DSupp Supp dec TotalDB.DecNoBot
  rw [MatrixMap.amplifyLeft_conj]
  rfl

variable {S : Type} [Fintype S] [DecidableEq S] (m₀ : Finset S × M)

/-- **A sponge call keeps every decompressed support**: a sponge port commutes with every
decompressed projector. -/
theorem dsupp_post_sponge (G : Set (HwReg X Z (Finset S × M))) (i : SpongePort) {B : QReg}
    (E : QReg) (ℓ : B ≃ (recHwSpec X Z S M).In (.inl (.inl (.inl i))) × E)
    (r : (recHwSpec X Z S M).Result (.inl (.inl (.inl i))))
    {ρ : SubState (B × HwReg X Z (Finset S × M))} (hρ : DSupp G ρ.matrix) :
    DSupp G (((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inl i))) E ℓ).post ρ
      r).matrix := by
  classical
  have hc : ∀ r', ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inl (.inl i)))).branch r' ∘ₗ
      (MatrixMap.conj (hwDecProj G)).amplifyLeft ((recHwSpec X Z S M).In (.inl (.inl (.inl i)))) =
      (MatrixMap.conj (hwDecProj G)).amplifyLeft ((recHwSpec X Z S M).Out (.inl (.inl (.inl i))))
        ∘ₗ ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inl (.inl i)))).branch r' := by
    intro r'
    cases i <;> exact branch_comm_of_commute
      (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ _ r') (hwPort_commute_hwDecProj G _)
  rw [← ecut_eq_iff] at hρ
  refine (ecut_eq_iff G _).mp ?_
  have he : ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inl i))) E ℓ).post
      (Sector.ecut G ρ) r =
      Sector.ecut G (((runtimeR (X := X) (Z := Z) m₀).queryStep (.inl (.inl (.inl i))) E ℓ).post
        ρ r) :=
    SubState.ext (Sector.queryStep_comm_of_step_comm (runtimeR m₀) (hwDecProj G) hc E ℓ r
      ρ.matrix)
  rw [← he, hρ]

end generic

end leanSphincs.QuantumGame.Qrom.Assembly.Trial

end
