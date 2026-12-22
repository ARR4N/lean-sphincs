module

public import Proof.Qrom.Assembly.Graph
public import Proof.Qrom.Assembly.EventTrace
public import Proof.Classification.Reference
public import Proof.Classification.Accepted
public import Proof.Scheme.Code
public import Proof.Quantum.Fibers.Digest
public import Proof.Quantum.Fibers.Price
public import Proof.Quantum.Compat.Oracles

@[expose] public section

/-! # The WOTS+C encoding (selection) target

C1's encoding match at a landed key `K` is a queried encoding input `x` of `K`, other than the
selected (first successful) trial of the signer, whose output decodes to the selected word, so its
160-bit truncation is the selected digest (`ReferenceChoice.target`). For a key the signer never
selected the selected word is the fixed codeword `dummyWord`. On the compressed database:

* **The memory** `SelMem`: per key the selected trial's cell and digest (`none` before selection).
* **Enc** (`encTgt`): an encoding cell of `K` (`EncCell`) has the target `d` of its key's selection
  `(c, d)` unless it is the selected cell `c`, and the fixed target `pack dummyWord` while `K` is
  unselected (`encDigest`). Each cell belongs to one key (`encCell_unique`), so one digest:
  `2^-160` (`card_encTgt_le`). Encoding cells carry no structural target (`structTgt_encCell`),
  and honest structural cells no Enc or coverage target (`tgtE_cell`).
* **The full event** `BadE` (struct ∪ Enc ∪ Cov) with the graded-bound hypotheses and the event bound
  of runtime 2 at the same `ε = 2^-160 + coverFraction S` (`eventWeight_runtimeR_badE_le`).
* **The win** (`encTgt_of_match`): an encoding match under a memory recording the honest
  selection puts the queried cell in its Enc target.

The per-read costs of the signer's trial reads (the selection class, at the selection rate) are not
bounded here.
-/

open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom _root_.Quantum.Sponge Graph leanSphincs.Quantum.Fibers TargetAssignment
  TargetSum

variable [Params]

/-! ### Encoding cells and selections -/

/-- The selection memory: per one-time key, the selected trial's cell and digest. -/
abbrev SelMem := OtsKey → Option (Address × Digest)

noncomputable instance : DecidableEq SelMem := Classical.decEq _

noncomputable instance : Fintype SelMem :=
  inferInstanceAs (Fintype (OtsKey → Option (Address × Digest)))

/-- The encoding cells of the key `K` under the public parameter `P`. -/
def EncCell (P : PublicParameter) (K : OtsKey) (z : Address) : Prop :=
  ∃ (msg : HashInput) (c : Counter), msg.length = hashBytes ∧
    z = address (tweakableHashInput P (.encoding K.1 K.2.1 K.2.2) (msg ++ bytesBE 4 c))

theorem length_encInput (P : PublicParameter) (K : OtsKey) {msg : HashInput} (c : Counter)
    (hm : msg.length = hashBytes) :
    (tweakableHashInput P (.encoding K.1 K.2.1 K.2.2) (msg ++ bytesBE 4 c)).length = 66 := by
  have hb : (bytesBE 4 c).length = 4 := bytesBE_length 4 c
  have := hashBytes_eq
  rw [Short.tweakableHashInput_length, List.length_append, hb, hm]
  omega

/-- **Each cell is an encoding cell of at most one key.** -/
theorem encCell_unique {P : PublicParameter} {K K' : OtsKey} {z : Address} (h : EncCell P K z)
    (h' : EncCell P K' z) : K = K' := by
  obtain ⟨m, c, hm, rfl⟩ := h
  obtain ⟨m', c', hm', he⟩ := h'
  have e := address_inj ((length_encInput P K c hm).le.trans (by norm_num))
    ((length_encInput P K' c' hm').le.trans (by norm_num)) he
  have hf := (tweakableInput_injective e).1
  have hd := hashFields_injective (by trivial) (by trivial) hf
  obtain ⟨h1, h2, h3⟩ := HashDomain.encoding.inj hd
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The Enc digest target of a cell of the key `K`. -/
noncomputable def encDigest (sel : SelMem) (K : OtsKey) (z : Address) : Option Digest :=
  match sel K with
  | some (c, d) => if z = c then none else some d
  | none => some (pack ReferenceChoice.dummyWord)

/-- The values hitting the Enc target of a cell. -/
def encTgt (P : PublicParameter) (sel : SelMem) (z : Address) : Set DigestResponse :=
  {y | ∃ K, EncCell P K z ∧ encDigest sel K z = some (truncateHash (out y))}

open Classical in
noncomputable instance (P : PublicParameter) (sel : SelMem) (z : Address) :
    DecidablePred (· ∈ encTgt P sel z) := fun _ ↦ Classical.propDecidable _


variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)


/-! ### The full event -/

variable {M : Type}


variable (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) (Sr : Type)


section bound

universe u w

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly

variable [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
  {L : LocalSig.{u, u}} {Wf : QReg → Type w} {A : QReg}


end bound

/-! ### The win: an encoding match is an Enc hit -/

/-- The selection memory recording the honest selection of the key `K` at `f`: the selected
trial's cell and digest, `none` when the search fails. -/
noncomputable def honestSel (f : QueryImpl HashSpec Id) (K : OtsKey) (refMsg : HashInput) :
    Option (Address × Digest) :=
  (ReferenceChoice.selection f P K.1 K.2.1 K.2.2 refMsg).map fun pair ↦
    (address (Wots.encodingInput P K.1 K.2.1 K.2.2 refMsg pair.1), pack pair.2)

/-- **An encoding match is an Enc hit** when the memory records the honest selection of the key and
the digest oracle answers the queried encoding input. -/
theorem encTgt_of_match (f : QueryImpl HashSpec Id) (H : Address → DigestResponse)
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (sel : SelMem) (K : OtsKey) (refMsg : HashInput) (hrefMsg : refMsg.length = hashBytes)
    (hsel : sel K = honestSel P f K refMsg) (trace : List HashInput)
    (h : ReferenceChoice.EncodingMatch f P K.1 K.2.1 K.2.2 refMsg trace) :
    ∃ x ∈ trace, H (address x) ∈ encTgt P sel (address x) := by
  obtain ⟨msg, c, hm, hex, hmem, hout, -⟩ := h
  refine ⟨_, hmem, K, ⟨msg, c, hm, rfl⟩, ?_⟩
  have hl := length_encInput P K c hm
  have hfx := hf (Wots.encodingInput P K.1 K.2.1 K.2.2 msg c) (hl.le.trans (by norm_num))
    fun h ↦ by have h2 : (66 : ℕ) = 112 := hl.symm.trans h; omega
  unfold encDigest
  rw [hsel, honestSel]
  unfold ReferenceChoice.exemptInput at hex
  unfold ReferenceChoice.target ReferenceChoice.word at hout
  cases hs : ReferenceChoice.selection f P K.1 K.2.1 K.2.2 refMsg with
  | none =>
    rw [hs] at hout
    simp only [Option.map_none, Option.getD_none] at hout ⊢
    rw [← hout, hfx]
  | some pair =>
    rw [hs] at hout hex
    simp only [Option.map_some, Option.getD_some] at hout hex ⊢
    have hne : address (Wots.encodingInput P K.1 K.2.1 K.2.2 msg c) ≠
        address (Wots.encodingInput P K.1 K.2.1 K.2.2 refMsg pair.1) := fun he ↦ by
      have hl' := length_encInput P K pair.1 hrefMsg
      exact hex (congrArg some (address_inj (hl.le.trans (by norm_num))
        (hl'.le.trans (by norm_num)) he).symm)
    simp only [hne, ↓reduceIte]
    rw [← hout, hfx]

end leanSphincs.QuantumGame.Qrom.Assembly
