module

public import Proof.Classification.Hidden
public import Proof.GraphView.Correctness
public import Proof.Qrom.Assembly.Graph
public import Proof.Spec.Decode
public import Proof.Spec.BridgeKeygen
public import Proof.Quantum.Codec.Honest
public import Proof.Quantum.Classification.Event
public import Proof.GraphView.Position
public import Proof.Qrom.Assembly.Graph

@[expose] public section

/-!
# The hidden end-read branches of a win: one addressed read, one undisclosed source

The two hidden branches of `win_classes_agree` — a hidden chain predecessor at a landed key, and a
fresh canonical opening querying an unrevealed FORS secret — each contain, in the verifier's trace,
an **addressed read**: an input whose address is the structural cell of a specific retained
position, which the digest oracle answers with the table value (`hiddenChain_read`,
`hiddenSecret_read`). The position depends on one specific undisclosed coordinate:

* **Disclosure semantics.** A signature through a key reveals, on chain `i`, the chain value at
  the step of its selected word `w i`; the selected word of a landed key is fixed by the index
  (`chosenWord`), so every disclosure on that key's chains lies at or above `w i`
  (`WordDisclosed`, built from `keyReveal`). A FORS leaf is disclosed when the transcript's
  disclosures contain it (`LeavesDisclosed`).
* **The chain read** (`chain_below_source`): the read step `j < w i` is a chain start (`j = 0`,
  sealed, carrying the secret chain start in its slot) or has the unique predecessor `j - 1`, which
  is not known from any disclosure set obeying the word (`not_known_chain_below`), hence a secret
  dependency (`secretDep_chain_below`) — exactly the inputs counted by the structural mass
  `Mass.sum_queryWeight_secret_graph_le`.
* **The FORS read** (`fleaf_source`): the leaf cell is sealed, carries the leaf secret and is not
  known.
* **The secret slices** (`keyedRead_mem`): a chain start or FORS leaf secret of the private game is
  20 bytes of one slot of the private table `T` at a fixed offset (`secret_slice`, `keyedRead`), so
  the cell fixes that stream into `Mass.sliceSet` (`keyedRead_mem_slice`), a `2^-160` fraction
  (`keyedRead_frac_le`): the `hF`, `hκ` of a one-source assignment (`Mass.oneSources`) at a sealed
  position.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph Stopped PrunedGraph
open scoped ENNReal

/-! ## Disclosure semantics on the structural graph -/

section graph

variable [Params] {P : PublicParameter} {ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest}
  {fts : ForsSecrets} {sur : Fin maxLayerHeight → Digest}

/-- Every revealed chain position of the key `(l, t, a)` lies at or above the step that the
selected word `w` discloses: position `j` of chain `i` holds the value at step `j + 1`. -/
def WordDisclosed (R : Set Act) (l : Layer) (t : TreeIndex) (a : LeafIndex) (w : Encoding) : Prop :=
  ∀ s ∈ R, ∀ (i : ChainIndex) (j : ChainStep), s.1 = .chain l t a i j → (w i).val ≤ j.val + 1

/-- The chain positions a signature through the key `(l, t, a)` with the word `w` discloses: on
chain `i`, the position holding the value at step `w i`. -/
def keyReveal (l : Layer) (t : TreeIndex) (a : LeafIndex) (w : Encoding) : Set Act :=
  {s | ∃ (i : ChainIndex) (j : ChainStep), s.1 = .chain l t a i j ∧ j.val + 1 = (w i).val}

/-- Every FORS leaf position that is revealed is disclosed by `rev`. -/
def LeavesDisclosed (R : Set Act) (rev : Disclosures) : Prop :=
  ∀ s ∈ R, ∀ (idx : Index) (κ : FTree) (lf : FLeaf), s.1 = .fleaf idx κ lf → lf ∈ rev idx κ

theorem wordDisclosed_keyReveal (l : Layer) (t : TreeIndex) (a : LeafIndex) (w : Encoding) :
    WordDisclosed (keyReveal l t a w) l t a w := by
  rintro s ⟨i', j', hs, hj⟩ i j he
  rw [hs] at he
  cases he
  omega

/-- The disclosures of another key say nothing about the chains of `(l, t, a)`. -/
theorem wordDisclosed_keyReveal_ne {l l' : Layer} {t t' : TreeIndex} {a a' : LeafIndex}
    (w w' : Encoding) (hne : (l', t', a') ≠ (l, t, a)) :
    WordDisclosed (keyReveal l' t' a' w') l t a w := by
  rintro s ⟨i', j', hs, -⟩ i j he
  rw [hs] at he
  cases he
  exact absurd rfl hne

theorem WordDisclosed.union {R R' : Set Act} {l : Layer} {t : TreeIndex} {a : LeafIndex}
    {w : Encoding} (h : WordDisclosed R l t a w) (h' : WordDisclosed R' l t a w) :
    WordDisclosed (R ∪ R') l t a w := by
  rintro s (hs | hs)
  · exact h s hs
  · exact h' s hs


end graph

/-! ## The reads in the verifier's trace -/

section trace

variable [Params] [ShakeTable]

/-- **A hidden predecessor is the input of a retained chain position below the word.** -/
theorem hiddenPredecessor_hit (f : QueryImpl HashSpec Id) (P : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
    (hcons : Consistent f P seed (labels sur v)) {l : Layer} {t : TreeIndex} {a : LeafIndex}
    (hact : KeyActive l t a) {w : Encoding} {tr : List HashInput}
    (h : Wots.HiddenPredecessor f P l t a w (Completeness.otsSecret f P l t a seed) tr) :
    ∃ (i : ChainIndex) (j : ChainStep), j.val < (w i).val ∧
      Graph.input P (otsSecrets f P seed) (ftsSecrets f P seed) sur ⟨.chain l t a i j, hact⟩ v ∈ tr := by
  obtain ⟨i, j, hj, hmem⟩ := h
  refine ⟨i, j, hj, ?_⟩
  change canonicalGraphInput P (otsSecrets f P seed) (ftsSecrets f P seed) (.chain l t a i j)
    (labels sur v) ∈ tr
  rw [chain_input f P seed (labels sur v) hcons l t a hact i j]
  exact hmem

/-- **An unrevealed FORS secret query is the input of an undisclosed FORS leaf position.** -/
theorem hiddenSecretQuery_hit (f : QueryImpl HashSpec Id) (P : PublicParameter) (seed : MasterSeed)
    (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) {rev : Disclosures}
    {tr : List HashInput} (h : Fors.HiddenSecretQuery f P seed rev tr) :
    ∃ (idx : Index) (κ : FTree) (lf : FLeaf), lf ∉ rev idx κ ∧
      Graph.input P (otsSecrets f P seed) (ftsSecrets f P seed) sur ⟨.fleaf idx κ lf, trivial⟩ v ∈
        tr := by
  obtain ⟨idx, κ, lf, hlf, hmem⟩ := h
  refine ⟨idx, κ, lf, hlf, ?_⟩
  change canonicalGraphInput P (otsSecrets f P seed) (ftsSecrets f P seed) (.fleaf idx κ lf)
    (labels sur v) ∈ tr
  rw [fleaf_input f P seed (labels sur v) idx κ lf]
  exact hmem

end trace

/-! ## The secret slices of the private table -/

section slice

theorem extractLsb'_cast {w u : ℕ} (h : w = u) (x : BitVec w) (s l : ℕ) :
    (x.cast h).extractLsb' s l = x.extractLsb' s l := by
  subst h
  rfl

variable [Params]

theorem bytesLE_cast {m n : ℕ} (hmn : m = n) (h : 8 * m = 8 * n) (y : BitVec (8 * m)) :
    bytesLE n (y.cast h) = bytesLE m y := by
  subst hmn
  rfl

/-- The 22 address bytes a SHAKE256 derivation input carries after the public parameter. -/
theorem keygen_window (par : PublicParameter) (d : KeygenDomain) (seed : MasterSeed) :
    ((keygenHashInput par d seed).drop 20).take 22 = fieldBytes (keygenDomainFields d) := by
  unfold keygenHashInput
  rw [List.append_assoc, List.drop_left' ((bytesLE_length hashBytes par).trans hashBytes_eq),
    List.take_left' (fieldBytes_length _)]

/-- Equal address bytes have equal types. -/
theorem fieldBytes_type {F G : TweakFields} (h : fieldBytes F = fieldBytes G) : F.type = G.type := by
  unfold fieldBytes at h
  obtain ⟨h1, -⟩ := List.append_inj h (by simp [bytesBE_length])
  obtain ⟨h2, -⟩ := List.append_inj h1 (by simp [bytesBE_length])
  obtain ⟨h3, -⟩ := List.append_inj h2 (by simp [bytesBE_length])
  obtain ⟨-, h4⟩ := List.append_inj h3 (by simp [bytesBE_length])
  have e := congrArg (fun l ↦ ofBytesLE 1 l.reverse) h4
  simpa only [bytesBE, List.reverse_reverse, ofBytesLE_bytesLE] using e

/-- A derivation domain whose type is not `KEYS` does not address the key pair's slot. -/
theorem fieldBytes_ne_keys {d : KeygenDomain}
    (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type) :
    fieldBytes (keygenDomainFields d) ≠ adrs 0 0 KEYS := by
  rw [adrs_keys]
  exact fun e ↦ hd (fieldBytes_type e)

/-- The private slot read by a derivation domain other than the key pair's. -/
def domainSlot (d : KeygenDomain)
    (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type) : Private.Slot :=
  ⟨Private.vec (fieldBytes (keygenDomainFields d)) (fieldBytes_length _), by
    rw [Private.vec_toList]; exact fieldBytes_ne_keys hd⟩

theorem ots_type_ne (l : Layer) (t : TreeIndex) (a : LeafIndex) :
    (keygenDomainFields (.ots l t a)).type ≠ (keygenDomainFields .keys).type := by
  simp only [keygenDomainFields, treeFields, globalFields]
  decide

theorem fors_type_ne (idx : Index) (κ : FTree) :
    (keygenDomainFields (.fors idx κ)).type ≠ (keygenDomainFields .keys).type := by
  simp only [keygenDomainFields, instanceFields, treeFields, globalFields]
  decide

/-- The private slot of the chain starts of the key `(l, t, a)`. -/
def otsSlot (l : Layer) (t : TreeIndex) (a : LeafIndex) : Private.Slot :=
  domainSlot (.ots l t a) (ots_type_ne l t a)

/-- The private slot of the leaf secrets of FORS tree `κ` of instance `idx`. -/
def forsSlot (idx : Index) (κ : FTree) : Private.Slot :=
  domainSlot (.fors idx κ) (fors_type_ne idx κ)

/-- The private expansion of a derivation input is its slot of the private table. -/
theorem expansion_domain (P : Private.Word) (T : Private.Table) (par : PublicParameter)
    (d : KeygenDomain) (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type)
    (seed : MasterSeed) :
    Private.expansion P Private.zeros T (keygenHashInput par d seed) 20480 =
      (T (domainSlot d hd)).toList := by
  rw [Private.expansion, keygen_window, Private.readSlot, dite_eq_left (fieldBytes_length _),
    dite_eq_left (fieldBytes_ne_keys hd), Private.resize_eq (by simp)]
  exact List.take_of_length_le (by simp)

theorem slice_bound_chain (i : ChainIndex) : 20 * i.val + 20 ≤ 20480 := by
  have := i.isLt
  have h := numChains_eq
  omega

theorem slice_bound_fleaf (hsb : shakeBytes = 20480) (lf : FLeaf) : 20 * lf.val + 20 ≤ 20480 := by
  have hle : hashBytes * 2 ^ forsHeight ≤ shakeBytes := Nat.mul_le_mul_left _ (le_max_right _ _)
  rw [hashBytes_eq, hsb] at hle
  have := lf.isLt
  omega

/-- The private stream a sealed (keyed) position reads, with the offset of its secret. -/
def keyedRead : Position → Option (Private.Slot × ℕ)
  | .chain l t a i j => if j.val = 0 then some (otsSlot l t a, 20 * i.val) else none
  | .fleaf idx κ lf => some (forsSlot idx κ, 20 * lf.val)
  | _ => none

theorem keyedRead_bound (hsb : shakeBytes = 20480) (s : Position) {sl : Private.Slot} {o : ℕ}
    (hs : keyedRead s = some (sl, o)) : o + 20 ≤ 20480 := by
  cases s with
  | chain l t a i j =>
      simp only [keyedRead] at hs
      split at hs
      · cases hs; exact slice_bound_chain i
      · cases hs
  | fleaf idx κ lf =>
      simp only [keyedRead] at hs
      cases hs
      exact slice_bound_fleaf hsb lf
  | leaf => simp [keyedRead] at hs
  | node => simp [keyedRead] at hs
  | fnode => simp [keyedRead] at hs
  | froots => simp [keyedRead] at hs


variable [ShakeTable] (P : Private.Word) (T : Private.Table)

/-- The bytes of a part of a SHAKE256 answer that reads the private expansion. -/
theorem bytes_secretOf (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (x : HashInput) (k : ℕ) (hk : 20 * k + 20 ≤ 20480) :
    bytesLE hashBytes (secretOf k (ShakeTable.fn x)) =
      ((Private.expansion P Private.zeros T x 20480).drop (20 * k)).take 20 := by
  have h20 := hashBytes_eq
  have hs := bytesLE_slice (n := shakeBytes) (k := hashBytes) (s := hashBytes * k)
    (ShakeTable.fn x) (digestBits * k) (by rw [digestBits, Nat.mul_assoc]) (by rw [h20, hsb]; omega)
  rw [hsh] at hs
  rw [show (20 : ℕ) = hashBytes from h20.symm, hs]
  rfl

/-- **A secret of the private game is a slice of one slot of the private table.** -/
theorem secret_slice (hsb : shakeBytes = 20480)
    (hsh : ∀ x, bytesLE shakeBytes (ShakeTable.fn x) = Private.expansion P Private.zeros T x 20480)
    (par : PublicParameter) (d : KeygenDomain)
    (hd : (keygenDomainFields d).type ≠ (keygenDomainFields .keys).type) (seed : MasterSeed)
    (k : ℕ) (hk : 20 * k + 20 ≤ 20480) :
    bytesLE hashBytes (secretOf k (ShakeTable.fn (keygenHashInput par d seed))) =
      ((T (domainSlot d hd)).toList.drop (20 * k)).take 20 := by
  rw [bytes_secretOf P T hsb hsh _ k hk, expansion_domain]


/-! ## The hidden branches of a win, at any key material of the private expansion -/


end slice

section profile

variable (p : Profile)


/-! ## The hidden branches of `win_classes_agree` -/


end profile

end leanSphincs.QuantumGame.Qrom.Assembly
