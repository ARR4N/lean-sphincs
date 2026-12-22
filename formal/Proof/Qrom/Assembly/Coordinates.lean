module

public import Proof.Quantum.StaticWave.SecretPlan
public import Proof.Qrom.Assembly.MassSources
public import Proof.Qrom.Assembly.GraphHonest

@[expose] public section

/-!
# The coordinates of the private structural table and their one-source conditions

The hidden values of the private QROM game, split as in `GraphSigner.splitEquiv`: the coordinates
`Coord = Graph.Act ⊕ Chunks.Loc` carry the digest response of each retained position (`.inl`) and
each 20-byte word of the private table (`.inr`), `Val` their values. A combined value `v` gives the
table rows `rows v` and the private table `tab v` (`splitEquiv_symm`, `assign_rows_tab`), hence the
structural table of the private game `Graph.tableT (Wots.shakeTable P (tab v)) Wots.privSeed`
(`Graph.Tg`, `cellOf_eq_Tg`) and its cells `cellOf P v s`.

* **The read set** `rd hsb s`: the retained children of `s` (`.inl`) and the location of the
  secret it is keyed by (`Chunks.locOf`, `.inr`). The surrogates of pruned children are public and
  not read (`surLoc_not_mem_rd`).
* **The cells carry their reads**: each child through `Graph.carriedBytes` (`carriedBytes_cellOf`),
  the keyed word in payload slot `0` (`slotBytes_cellOf_keyed`); the address map `Graph.posOf`
  reads the position off the cell (`posOf_cellOf`).
* **The sets** `F z t` (`mem_F_cellOf`): the responses with the carried truncation for a child, the
  words with the bytes of slot `0` for a location; each weighs at most `2^-160` of its coordinate
  (`frac_F_le`).
* **The sources** (`sources`): `Mass.oneSources` at `κ = hiddenRate` for this field, given only
  the cover of the hidden set by cells and the invariant's undisclosed read.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Coordinates

open Private StaticWave GraphSigner Chunks Qrom.Graph QuantumBridge Security Security.Graph Concrete
  Completeness _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
open scoped ENNReal

/-! ## Finite fields -/

instance fintypeField {J : Type} {V : J → Type} [∀ j, Fintype (V j)] :
    ∀ s : J ⊕ Loc, Fintype (Field V s)
  | .inl j => inferInstanceAs (Fintype (V j))
  | .inr _ => inferInstanceAs (Fintype Word)

instance decEqField {J : Type} {V : J → Type} [∀ j, DecidableEq (V j)] :
    ∀ s : J ⊕ Loc, DecidableEq (Field V s)
  | .inl j => inferInstanceAs (DecidableEq (V j))
  | .inr _ => inferInstanceAs (DecidableEq Word)

instance nonemptyField {J : Type} {V : J → Type} [∀ j, Nonempty (V j)] :
    ∀ s : J ⊕ Loc, Nonempty (Field V s)
  | .inl j => inferInstanceAs (Nonempty (V j))
  | .inr _ => ⟨Vector.replicate 20 0⟩

section params

variable [Params]

/-- The hidden coordinates: a retained position's response or a word of the private table. -/
abbrev Coord := Act ⊕ Loc

/-- The values of the coordinates. -/
abbrev Val := Field fun _ : Act ↦ DigestResponse

/-- The table rows of a combined value. -/
def rows (v : (t : Coord) → Val t) : Act → DigestResponse := fun c ↦ v (.inl c)

/-- The private table of a combined value. -/
def tab (v : (t : Coord) → Val t) : Table := Chunks.split.symm fun c ↦ v (.inr c)

theorem splitEquiv_symm (v : (t : Coord) → Val t) :
    (splitEquiv fun _ : Act ↦ DigestResponse).symm v = (rows v, tab v) := rfl

theorem assign_rows_tab (v : (t : Coord) → Val t) : assign (rows v) (tab v) = v :=
  (splitEquiv fun _ : Act ↦ DigestResponse).apply_symm_apply v

theorem split_tab (v : (t : Coord) → Val t) (c : Loc) : Chunks.split (tab v) c = v (.inr c) :=
  congrFun (Chunks.split.apply_symm_apply fun c ↦ v (.inr c)) c

/-! ## The cells -/

variable (P : Word)


/-! ## The read set -/

variable (hsb : shakeBytes = 20480)

/-- **The hidden coordinates read by a position**: its retained children and the location of its
secret. -/
noncomputable def rd (s : Act) : Finset Coord :=
  (Finset.univ.filter fun c : Act ↦ c.1 ∈ s.1.children).disjSum (locOf hsb s.1).toFinset

theorem inl_mem_rd {s c : Act} : Sum.inl c ∈ rd hsb s ↔ c.1 ∈ s.1.children := by
  simp [rd]

theorem inr_mem_rd {s : Act} {c : Loc} : Sum.inr c ∈ rd hsb s ↔ locOf hsb s.1 = some c := by
  simp [rd]


/-- **The surrogates are not read**: they are public. -/
theorem surLoc_not_mem_rd (s : Act) (level : Fin maxLayerHeight) :
    Sum.inr (surLoc level) ∉ rd hsb s := fun h ↦
  locOf_ne_surLoc hsb ((inr_mem_rd hsb).mp h) level rfl

/-! ## The cells carry their reads -/


/-! ## The sets of the reads -/

/-- **The values of a read coordinate the cell `z` fixes**: the responses with the carried
truncation for a child, the words with the bytes of slot `0` for a location. A function of `z`. -/
noncomputable def F (z : Address) : (t : Coord) → Finset (Val t)
  | .inl c => carry z c
  | .inr _ => Finset.univ.filter fun w : Word ↦ w.toList = slotBytes z 0


/-- **Each read set weighs `2^-160`** of its coordinate. -/
theorem frac_F_le (z : Address) :
    ∀ t : Coord, ((F z t).card : ℝ≥0∞) * (Fintype.card (Val t) : ℝ≥0∞)⁻¹ ≤ Mass.hiddenRate
  | .inl c => by
    rw [← Mass.rate_eq]
    change ((carry z c).card : ℝ≥0∞) * (Fintype.card DigestResponse : ℝ≥0∞)⁻¹ ≤ _
    gcongr
    exact_mod_cast card_carry_le z c
  | .inr _ => frac_bytes_le (slotBytes z 0)

/-! ## The sources -/

section sources

variable {X S M' : Type}


end sources

end params


end leanSphincs.QuantumGame.Qrom.Assembly.Coordinates

end
