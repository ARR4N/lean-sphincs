module

public import Proof.Quantum.Multi.Award
public import Proof.Quantum.StaticWave.StageCost

@[expose] public section

/-!
# Lifted stages, user-ordered setup and the tagged template

* `liftT_bind₂`, `liftT_revealThen`, `liftT_progThen`, `liftT_next`: the lift of a local stage
  is computed structurally; a fetch of `f` becomes the fetch of its tagged coordinates
  (`Fetch.tag`, `Fetch.get_tag`). `Legal.liftT`: lifted stages are legal.
* `seqUsers n f`: the stages of all users in the order `0, …, n-1`, collecting their results.
  Legal, free and erasable to `pure` when every user's stage is.
* `taggedErased`: the erasure target of `Keyed.template`: direct calls become sponge calls,
  user `u`'s requests the framed erased signer of `u`. `erases_template`, `disc_template`,
  `keeps_template`: the template inherits the erasure, disclosure and label properties of the
  signers of all users.
-/

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor StaticWave.GraphSigner
open Stopped (Answer framed wires Erases)

/-! ## The stages of all users in order -/

section users

variable {s : QuantumOracleSpec.{0, 0}} {B : QReg} {α : Type}

/-- **The stages of all users**, user `0` first, collecting their results. -/
noncomputable def seqUsers : (n : ℕ) → (Fin n → QComp s B B α) → QComp s B B (Fin n → α)
  | 0, _ => QuantumComp₂.pure Fin.elim0
  | n + 1, f => (f 0).bind fun a ↦ (seqUsers n fun u ↦ f u.succ).bind fun r ↦
      QuantumComp₂.pure (Fin.cons a r)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop}

theorem seqUsers_legal : ∀ {n : ℕ} {f : Fin n → Stage X Z D M good B α},
    (∀ u, Legal (f u)) → Legal (seqUsers n f)
  | 0, _, _ => legal_pure _
  | _ + 1, _, h => (h 0).bind fun _ ↦ (seqUsers_legal fun u ↦ h u.succ).bind fun _ ↦ legal_pure _

theorem seqUsers_cost (v : (s : S) → D s) (κ : (recHwSpec X Z S M).Port → ℕ) :
    ∀ {n : ℕ} {f : Fin n → Stage X Z D M good B α},
    (∀ u, IFreeM.IsChargeBound (realizeT v (f u)) (portCharge κ) 0) →
      IFreeM.IsChargeBound (realizeT v (seqUsers n f)) (portCharge κ) 0
  | 0, _, _ => IFreeM.isChargeBound_pure _ _
  | _ + 1, f, h => by
    rw [seqUsers, realizeT_bind₂]
    refine FreeM₂.isChargeBound_bind (n₂ := 0) (h 0) fun _ ↦ ?_
    rw [realizeT_bind₂]
    exact FreeM₂.isChargeBound_bind (n₂ := 0) (seqUsers_cost v κ fun u ↦ h u.succ) fun _ ↦
      IFreeM.isChargeBound_pure _ _

theorem seqUsers_erases {L : Hw X Z} {v : (s : S) → D s} :
    ∀ {n : ℕ} {f : Fin n → Stage X Z D M good B α} {a : Fin n → α},
    (∀ u, Erases L v (f u) (QuantumComp₂.pure (a u))) →
      Erases L v (seqUsers n f) (QuantumComp₂.pure a)
  | 0, _, a, _ => by
    rw [show a = Fin.elim0 from funext fun u ↦ u.elim0]
    exact Erases.pure _
  | _ + 1, f, a, h => by
    have he : a = Fin.cons (α := fun _ ↦ α) (a 0) fun u ↦ a u.succ := (Fin.cons_self_tail a).symm
    rw [he]
    have ih : Erases L v (seqUsers _ fun u ↦ f u.succ) (QuantumComp₂.pure fun u ↦ a u.succ) :=
      seqUsers_erases fun u ↦ h u.succ
    refine (h 0).bind (k' := fun b ↦ QuantumComp₂.pure (Fin.cons (α := fun _ ↦ α) b fun u ↦ a u.succ))
      fun b ↦ ?_
    have hb := ih.bind (k := fun r ↦ QuantumComp₂.pure (Fin.cons (α := fun _ ↦ α) b r))
      (k' := fun r ↦ QuantumComp₂.pure (Fin.cons (α := fun _ ↦ α) b r)) fun r ↦ Erases.pure _
    exact hb

end users

/-! ## The tagged template -/

section template

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B : QReg} {α : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)

/-- **The erasure target of the tagged template**: direct calls are sponge calls, user `u`'s
requests the framed erased signer of `u`. -/
noncomputable def taggedErased (sy : Fin n → Answer (hwReadSpec X Z Unit)) :
    {A : QReg} → IFreeM (SignTree (taggedSpec n (wires ports X Z))) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (hwReadSpec X Z Unit)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ taggedErased sy (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.inl (ports i)) E e) fun r ↦ taggedErased sy (k r)
  | _, .liftBind (.query (.sign u m) E e) k =>
    QuantumComp₂.bind (framed (sy u) m E e) fun r ↦ taggedErased sy (k (ULift.up r))

variable {sg : Fin n → Answer (tmplSpec X Z S D M good)} {sy : Fin n → Answer (hwReadSpec X Z Unit)}
  {v : (s : S) → D s} {L : Hw X Z}

theorem erases_template (hs : ∀ u m A, Erases L v (sg u m A) (sy u m A))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) :
    Erases L v (Keyed.template ports sg x) (taggedErased ports sy x) := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a => exact Erases.pure a
  | primBind A B o k ih =>
    choose z hr hp using ih
    exact ⟨QuantumComp₂.primBind o z, DropRec.prim o hr, DropsTo.prim o hp⟩
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      choose z hr hp using ih
      exact ⟨QuantumComp₂.queryBind (.inl (.inl (ports i))) E e z,
        DropRec.sponge (ports i) E e hr, DropsTo.query (.inl (ports i)) E e hp⟩
    | sign u m =>
      change Erases L v ((framed (sg u) m E e).bind fun r ↦ Keyed.template ports sg (k r))
        ((framed (sy u) m E e).bind fun r ↦ taggedErased ports sy (k r))
      refine Erases.bind ?_ ih
      exact (hs u m A).bind fun r ↦ (Stopped.Erases.act _).bind fun _ ↦ Erases.pure r

theorem disc_template [DecidableEq S] (hs : ∀ u m A, Disc (sg u m A) ∅)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) : Disc (Keyed.template ports sg x) ∅ := by
  induction x using QuantumComp₂.inductionOn with
  | pure => trivial
  | primBind A B o k ih =>
    exact ⟨Finset.empty_subset _, fun r ↦ disc_mono _ Finset.subset_union_left (ih r.down)⟩
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact ⟨Finset.empty_subset _, fun r ↦ disc_mono _ Finset.subset_union_left (ih r.down)⟩
    | sign u m =>
      change Disc ((framed (sg u) m E e).bind fun r ↦ Keyed.template ports sg (k r)) ∅
      refine disc₂_bind _ _ ?_ fun r _ h ↦ disc_mono _ h (ih r)
      exact disc₂_bind _ _ (hs u m A) fun r T _ ↦ disc₂_bind _ _ (disc_act _ T) fun _ _ _ ↦ trivial

theorem keeps_template (hs : ∀ u m A, KeepsLab (sg u m A))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) : KeepsLab (Keyed.template ports sg x) := by
  induction x using QuantumComp₂.inductionOn with
  | pure => trivial
  | primBind A B o k ih => exact ⟨trivial, fun r ↦ ih r.down⟩
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact ⟨trivial, fun r ↦ ih r.down⟩
    | sign u m =>
      change KeepsLab ((framed (sg u) m E e).bind fun r ↦ Keyed.template ports sg (k r))
      refine keepsLab₂_bind _ _ ?_ ih
      exact keepsLab₂_bind _ _ (hs u m A) fun _ ↦ keepsLab₂_bind _ _ (keepsLab_act _) fun _ ↦ trivial

/-- **The tagged template is legal** when every user's signer is. -/
theorem legal_template [DecidableEq S] [Fintype M] [DecidableEq M]
    (hs : ∀ u m A, Legal (sg u m A)) (x : QComp (taggedSpec n (wires ports X Z)) B B α) :
    Legal (Keyed.template ports sg x) :=
  ⟨disc_template ports (fun u m A ↦ (hs u m A).disc) x,
    keeps_template ports (fun u m A ↦ (hs u m A).keeps) x⟩

end template

end leanSphincs.QuantumGame.Multi
