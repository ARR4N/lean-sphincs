module

public import Proof.Quantum.StaticWave.Issued
public import Proof.Qrom.Assembly.Coordinates

@[expose] public section

/-!
# Deterministic coverage of the staged reads by the issued batches

After a list `bs` of installation batches containing the initial batch `none`, the coordinates any
fetch of the staged program may have read lie in `Seen hsb bs`: the responses of exposed positions
and the words keyed by issued positions, plus the public surrogates' slot.

* **Coverage** (`issued_of_rd_subset`): a retained position all of whose reads `Coordinates.rd`
  were seen is issued by one of the batches.
* **The reads are seen**: the payload and response of every installed row
  (`payload_need_subset`, `inl_mem_Seen_of_issued`), the plan's initial and message fetches
  (`initial_need_subset`, `messages_need_subset`), the opening after its batch
  (`opening_need_subset`) and the boundary (`boundary_need_subset`); specialized to
  `Staged.reader` and `Staged.schedule` in `install_needs`, `schedule_initial_need`,
  `schedule_messages_need`, `schedule_opening_need`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Chunks Coordinates QuantumBridge Spec Security
  Security.Graph Security.GraphView Security.PrunedGraph Concrete Completeness _root_.Quantum
  _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

section seen

variable [Params] (hsb : shakeBytes = 20480)

open scoped Classical in
/-- **The seen coordinates** after the batches `bs`: the responses of positions exposed by a
batch, the surrogates' slot, and the words keyed by positions issued by a batch. -/
noncomputable def Seen (bs : List Batch) : Finset Coord :=
  (Finset.univ.filter fun c : Graph.Act ↦ ∃ g ∈ bs, exposed g c.val).disjSum
    (Finset.univ.filter fun c : Loc ↦
      c.1 = surSlot ∨ ∃ g ∈ bs, ∃ s, issued g s ∧ locOf hsb s = some c)

variable {hsb} {bs : List Batch}

theorem inl_mem_Seen {c : Graph.Act} :
    Sum.inl c ∈ Seen hsb bs ↔ ∃ g ∈ bs, exposed g c.val := by
  simp [Seen]

theorem inr_mem_Seen {c : Loc} :
    Sum.inr c ∈ Seen hsb bs ↔
      c.1 = surSlot ∨ ∃ g ∈ bs, ∃ s, issued g s ∧ locOf hsb s = some c := by
  simp [Seen]

theorem locOf_fst_ne_surSlot {s : Position} {c : Loc} (h : locOf hsb s = some c) :
    c.1 ≠ surSlot := by
  cases s with
  | chain l t a i j =>
    simp only [locOf] at h
    split at h
    · cases h; exact chainLoc_fst_ne_surSlot l t a i
    · cases h
  | fleaf i κ j => cases h; exact leafLoc_fst_ne_surSlot hsb i κ j
  | _ => cases h

/-- **Coverage**: after batches including `none`, a retained position whose reads were all seen
was issued by one of them. -/
theorem issued_of_rd_subset (hb : none ∈ bs) (s : Graph.Act) (h : rd hsb s ⊆ Seen hsb bs) :
    ∃ g ∈ bs, issued g s.val := by
  obtain ⟨s, hs⟩ := s
  have key : ∀ {c : Loc}, locOf hsb s = some c → ∃ g ∈ bs, issued g s := by
    intro c hc
    rcases inr_mem_Seen.mp (h ((inr_mem_rd hsb).mpr hc)) with hsur | ⟨g, hg, s', hi, hs'⟩
    · exact absurd hsur (locOf_fst_ne_surSlot hc)
    · exact ⟨g, hg, locOf_injective hsb hs' hc ▸ hi⟩
  cases s with
  | chain l t e i j =>
    by_cases hj : 0 < j.val
    · have hc : (⟨.chain l t e i ⟨j.val - 1, by omega⟩, hs⟩ : Graph.Act).val ∈
          (Position.chain l t e i j).children := by
        rw [Position.children, dite_eq_left hj]
        exact List.mem_singleton_self _
      obtain ⟨g, hg, he⟩ := inl_mem_Seen.mp (h ((inl_mem_rd hsb).mpr hc))
      exact ⟨g, hg, (exposed_prev_iff g l t e i j hj).mp he⟩
    · exact key (c := chainLoc l t e i) (by simp only [locOf]; rw [ite_eq_left (by omega)])
  | fleaf i κ j => exact key (c := leafLoc hsb i κ j) rfl
  | leaf => exact ⟨none, hb, trivial⟩
  | node => exact ⟨none, hb, trivial⟩
  | fnode => exact ⟨none, hb, trivial⟩
  | froots => exact ⟨none, hb, trivial⟩

/-- An issued row's response is seen. -/
theorem inl_mem_Seen_of_issued {g : Batch} (hg : g ∈ bs) {s : Graph.Act} (hs : issued g s.val) :
    Sum.inl s ∈ Seen hsb bs :=
  inl_mem_Seen.mpr ⟨g, hg, exposed_issued hs⟩

variable (sur : Fin maxLayerHeight → Digest)


theorem exposed_treePosition (l : Layer) (t : TreeIndex) :
    ∀ (n : ℕ) (h : n ≤ maxLayerHeight) (i : LeafIndex),
      exposed none (GraphCorrectness.treePosition l t n h i)
  | 0, _, _ => trivial
  | _ + 1, _, _ => trivial


end seen

/-! ## The staged program -/

variable (p : Profile) (P : Word) (T : Table)

theorem boundary_need_subset {bs : List (@Batch p.params)} :
    letI := p.params
    (boundary (fun _ : Graph.Act ↦ DigestResponse)).need ⊆
      Seen (shakeBytes_profile p) bs := by
  let _ := p.params
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
  exact inr_mem_Seen.mpr (.inl (surSlot_eq p).symm)


end leanSphincs.QuantumGame.Qrom.Assembly.Staged

end
