module

public import Proof.MultiUser.Cover.Potential

@[expose] public section

/-!
# The cover game of a key

The digests of a key are an index of `h` bits and a selection; its signature digests fall on the
`2^b` kept instances, which `place` puts among all instances. A digest is covered when the
selections opened in its instance cover its selection. In this shape the bound of the cover game
is `q · coverMax`, wherever the kept instances of the users lie.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Cover

variable {S : Type} [Fintype S] (covers : List S → S → Prop) {h b N r : ℕ}

/-- A digest is covered by signature digests: the selections opened in its instance cover its
selection. -/
def DigestCovered (signatures : List (Fin (2 ^ h) × S)) (digest : Fin (2 ^ h) × S) : Prop :=
  covers (openedAt signatures digest.1) digest.2

/-- The digest of a signature on kept instance `i`, among all digests. -/
def placeDigest (place : Fin N → Fin (2 ^ b) → Fin (2 ^ h)) (u : Fin N)
    (digest : Fin (2 ^ b) × S) : Fin (2 ^ h) × S :=
  (place u digest.1, digest.2)

omit [Fintype S] in
theorem openedAt_subset {I : Type} [DecidableEq I] {L L' : List (I × S)} (hsub : L ⊆ L') (i : I) :
    openedAt L i ⊆ openedAt L' i := by
  intro s hs
  simp only [openedAt, List.mem_map, List.mem_filter] at hs ⊢
  obtain ⟨d, ⟨hd, hi⟩, rfl⟩ := hs
  exact ⟨d, ⟨hsub hd, hi⟩, rfl⟩

omit [Fintype S] in
theorem digestCovered_mono (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s)
    (L L' : List (Fin (2 ^ h) × S)) (d : Fin (2 ^ h) × S) (hsub : L ⊆ L')
    (hc : DigestCovered covers L d) : DigestCovered covers L' d :=
  hmono _ _ _ (openedAt_subset hsub d.1) hc

omit [Fintype S] in
/-- The selections opened in a placed instance are those opened in the instance. -/
theorem openedAt_map_placeDigest (place : Fin N → Fin (2 ^ b) → Fin (2 ^ h)) (u : Fin N)
    (hplace : Function.Injective (place u)) (L : List (Fin (2 ^ b) × S)) (i : Fin (2 ^ b)) :
    openedAt (L.map (placeDigest place u)) (place u i) = openedAt L i := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    simp only [openedAt, List.map_cons, List.filter_cons, placeDigest] at ih ⊢
    by_cases hd : d.1 = i
    · simp [hd, ih]
    · have : place u d.1 ≠ place u i := fun heq => hd (hplace heq)
      simp [hd, this, ih]

omit [Fintype S] in
/-- Nothing is opened in an instance that is not kept. -/
theorem openedAt_map_placeDigest_of_not_mem (place : Fin N → Fin (2 ^ b) → Fin (2 ^ h))
    (u : Fin N) (L : List (Fin (2 ^ b) × S)) (i : Fin (2 ^ h)) (hi : ∀ j, place u j ≠ i) :
    openedAt (L.map (placeDigest place u)) i = [] := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    simp only [openedAt, List.map_cons, List.filter_cons, placeDigest] at ih ⊢
    simp [hi d.1, ih]

/-- The covered fraction of a user does not depend on where its kept instances lie. -/
theorem fraction_map_placeDigest (place : Fin N → Fin (2 ^ b) → Fin (2 ^ h)) (u : Fin N)
    (hplace : Function.Injective (place u)) (hnil : ∀ s, ¬ covers [] s)
    (L : List (Fin (2 ^ b) × S)) :
    fraction (DigestCovered (h := h) covers) (L.map (placeDigest place u)) =
      coveredFraction covers h b L := by
  classical
  unfold fraction coveredFraction
  congr 1
  · congr 1
    have hinj : Function.Injective (placeDigest (S := S) place u) := by
      rintro ⟨i, s⟩ ⟨j, t⟩ heq
      simp only [placeDigest, Prod.mk.injEq] at heq
      exact Prod.ext (hplace heq.1) heq.2
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext d
    rw [Finset.mem_image]
    constructor
    · intro hd
      have hd := (Finset.mem_filter.mp hd).2
      unfold DigestCovered at hd
      by_cases hmem : ∃ j, place u j = d.1
      · obtain ⟨j, hj⟩ := hmem
        refine ⟨(j, d.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hj rfl⟩
        rw [← hj, openedAt_map_placeDigest place u hplace] at hd
        exact hd
      · rw [openedAt_map_placeDigest_of_not_mem place u L d.1 fun j hj => hmem ⟨j, hj⟩] at hd
        exact absurd hd (hnil _)
    · rintro ⟨d', hd', rfl⟩
      have hd' := (Finset.mem_filter.mp hd').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold DigestCovered
      simpa [placeDigest, openedAt_map_placeDigest place u hplace] using hd'
  · simp [Fintype.card_prod]

/-- The bound of the cover game in this shape is `q · coverMax`. -/
theorem average_maxFraction_eq_coverMax (place : Fin N → Fin (2 ^ b) → Fin (2 ^ h))
    (hplace : ∀ u, Function.Injective (place u)) (hnil : ∀ s, ¬ covers [] s) :
    average (fun tape : Fin N × Fin r → Fin (2 ^ b) × S =>
        maxFraction (DigestCovered (h := h) covers) fun u =>
          (List.ofFn fun n : Fin r => tape (u, n)).map (placeDigest place u)) =
      coverMax covers h b N r := by
  unfold coverMax
  rw [← average_equiv (Equiv.curry (Fin N) (Fin r) (Fin (2 ^ b) × S))]
  refine congrArg average (funext fun tape => ?_)
  unfold maxFraction
  refine iSup_congr fun u => ?_
  rw [fraction_map_placeDigest covers place u (hplace u) hnil]
  rfl

variable [SampleableType (Fin (2 ^ b) × S)] [SampleableType (Fin (2 ^ h) × S)] [Nonempty S]


end leanSphincs.MultiUser.Cover

end
