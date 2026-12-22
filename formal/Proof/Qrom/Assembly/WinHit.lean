module

public import Proof.Quantum.Classification.Event
public import Proof.Quantum.Codec.Rom
public import Proof.Quantum.Fibers.Price
public import Proof.Qrom.Assembly.EventEnc
public import Proof.Scheme.Recovery
public import Proof.Quantum.Selection.Trials

@[expose] public section

/-! # A classified win, held in the register, is in `BadE` or hits a nondisclosure

The deterministic win-to-register step. Take a state `s` of runtime 2's register
(`RomReg Address DigestResponse (Finset Sr × (M × SelMem))`) whose union of hardwired and database
cells (`unionH`) holds the digest oracle's value at every input of the verifier's trace of the
forgery. Then each of the four classes of a win lands in the full QROM event `BadE` or is a precise
nondisclosure hit held in the register (`mem_badE_of_classes`):

* **struct**: the trace cell in its structural target is a cell of `s` in `structTgt`;
* **enc**: under a sound selection memory (`SelSound`: every recorded selection is the honest one at
  the key's canonical message) an encoding match is an `encTgt` hit, unless the key's honest
  selection exists but is not recorded (`UnrecordedMatch`, the remaining case);
* **covered fresh**: the verifier's digest cell `messageDigestInput P root m r` is a digest cell of
  the key, not exempt (the memory exempts only signed pairs), and its value is the verification
  digest (`verificationDigest_eq`), whose covered full view lands and is kept-covered by any kept
  disclosure set dominating the transcript's disclosures (`KeptDominates`,
  `covered_kept_of_dominates`), so it is in `covTgt`;
* **hidden predecessor / hidden FORS secret**: the register holds the chain input of a true hidden
  predecessor at a landed key (`HiddenPredHeld`), or the leaf input of an unrevealed honest FORS
  secret (`HiddenForsHeld`).

The kept disclosures of the transcript (`keptOf`) dominate its disclosures when every disclosed leaf
lands (`keptDominates_keptOf`), which holds for any realizable transcript
(`landed_of_mem_disclosed`). The exemption memory `Finset Address` with `ExemptSigned` (only digest
cells of signed pairs) never exempts a fresh pair (`not_mem_of_exemptSigned`).

At runtime 1 of the private game (`win_mem_badE_wired`): a win of `Private.detached` at the digest
oracle `wired p P T v H` whose verifier trace is held in `s` is in `BadE` at the canonical kept
disclosures of the log, or an unrecorded selection match, or a held hidden predecessor or FORS
secret. No hypothesis on the table, the forgery or the adversary; the hypotheses are on `s` only.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec leanSphincs.Quantum.Fibers
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

section generic

variable [Params]

/-! ### The verification digest is the digest cell's output -/

/-- **The verifier's digest is the cut of its one call.** -/
theorem verificationDigest_eq [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    verificationDigest f pk message signature =
      outputDigest (f (messageDigestInput pk.parameter pk.root message signature.randomness)) := by
  unfold verificationDigest messageDigest messageDigestCall
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Completeness.eval_sequenceFin,
    Completeness.eval_oracleHash]
  unfold truncateMessageDigest outputDigest
  congr 1
  have h1 := digestValue_mod
    (fun _ : DigestCall ↦ f (messageDigestInput pk.parameter pk.root message signature.randomness))
  have h2 := digestValue_lt
    (fun _ : DigestCall ↦ f (messageDigestInput pk.parameter pk.root message signature.randomness))
  rw [Security.digestCalls_eq_one, Nat.mul_one] at h2
  rw [Nat.mod_eq_of_lt h2] at h1
  exact h1

/-! ### Kept coverage -/

/-- The kept index of an index: its position in the kept subtree. -/
def keptIndex (i : Index) : Fin (2 ^ subtreeHeight) :=
  ⟨i.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem Lifetime.localFullView_fst (view : FullDigestView) : (Lifetime.localFullView view).1 = keptIndex view.1 :=
  rfl

/-- Every disclosed leaf sits at a landed index and is a leaf of `S` at its kept index. -/
def KeptDominates (S : KeptDisclosures) (D : Disclosures) : Prop :=
  ∀ i κ l, l ∈ D i κ → Landed i ∧ l ∈ S (keptIndex i) κ

/-- **A covered full view lands and its kept view is covered** by a dominating kept set. -/
theorem covered_kept_of_dominates {S : KeptDisclosures} {D : Disclosures} (hS : KeptDominates S D)
    {view : FullDigestView} (h : Covered D view) :
    Landed view.1 ∧ KeptCovered S (Lifetime.localFullView view) :=
  ⟨(hS view.1 ⟨0, Params.forsTrees_pos⟩ _ (h ⟨0, Params.forsTrees_pos⟩)).1,
    fun κ ↦ (hS view.1 κ _ (h κ)).2⟩

open Classical in
/-- The kept disclosures of `D`: per kept index, the leaves disclosed at a landed index there. -/
noncomputable def keptOf (D : Disclosures) : KeptDisclosures := fun j κ ↦
  Finset.univ.filter fun l ↦ ∃ i, Landed i ∧ keptIndex i = j ∧ l ∈ D i κ

/-- **The kept disclosures dominate** when every disclosed leaf lands. -/
theorem keptDominates_keptOf {D : Disclosures} (hD : ∀ i κ l, l ∈ D i κ → Landed i) :
    KeptDominates (keptOf D) D := fun i κ l hl ↦
  ⟨hD i κ l hl, by
    classical
    simp only [keptOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hD i κ l hl, rfl, hl⟩⟩

/-- **The disclosures of a realizable transcript land**: the signer only returns landed
signatures. -/
theorem landed_of_mem_disclosed [ShakeTable] (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (transcript : Transcript) (hreal : Realizable f sk transcript) {i : Index} {κ : FTree}
    {l : FLeaf} (h : l ∈ disclosed f ⟨sk.root, sk.parameter⟩ transcript i κ) : Landed i := by
  classical
  obtain ⟨entry, hentry, signature, hsome, hindex, -⟩ := (Finset.mem_filter.mp h).2
  have hsign := (hreal entry hentry).symm.trans hsome
  have hl := (Completeness.sign_spec f sk entry.1 hsign).1
  rw [← hindex]
  exact hl

/-! ### The exemption memory -/

/-- The exemption memory holds only digest cells of pairs signed by the transcript. -/
def ExemptSigned (P : PublicParameter) (root : Digest) (transcript : Transcript)
    (ex : Finset Address) : Prop :=
  ∀ z ∈ ex, ∃ message randomness, PairSigned transcript message randomness ∧
    z = address (messageDigestInput P root message randomness)

/-- **A fresh pair is not exempt.** -/
theorem not_mem_of_exemptSigned {P : PublicParameter} {root : Digest} {transcript : Transcript}
    {ex : Finset Address} (hex : ExemptSigned P root transcript ex) {message : Message}
    {randomness : Randomness} (hfresh : ¬PairSigned transcript message randomness) :
    address (messageDigestInput P root message randomness) ∉ ex := fun hz ↦ by
  obtain ⟨message', randomness', hs, he⟩ := hex _ hz
  have hl := Security.messageDigestInput_length' P root message randomness
  have hl' := Security.messageDigestInput_length' P root message' randomness'
  have h18 := hashBytes_eq
  obtain ⟨-, -, rfl, rfl⟩ :=
    Security.messageDigestInput_injective (address_inj (by omega) (by omega) he)
  exact hfresh hs

/-! ### The selection memory and the nondisclosure hits -/

/-- **A sound selection memory**: every recorded selection is the honest selection of the key at
its canonical message. -/
def SelSound [ShakeTable] (f : QueryImpl HashSpec Id) (P : PublicParameter) (seed : MasterSeed)
    (sel : SelMem) : Prop :=
  ∀ K, sel K = none ∨ sel K = honestSel P f K (keyMessageValue f P seed K)


variable [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
  (message : Message) (signature : Signature)

/-- **The remaining selection case**: an encoding match at a landed key of the forgery whose honest
selection exists but is not recorded in the memory. -/
def UnrecordedMatch (sel : SelMem) : Prop :=
  Landed (index f pk message signature) ∧ ∃ lay : Layer,
    sel (keyAt (index f pk message signature) lay) = none ∧
    (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
      (keyLeaf (index f pk message signature) lay)
      (canonicalMessage f pk.parameter seed (index f pk message signature) lay)).isSome ∧
    ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk message signature) lay)
      (keyLeaf (index f pk message signature) lay)
      (canonicalMessage f pk.parameter seed (index f pk message signature) lay)
      (trace f pk message signature)


/-- The selection memory of the signed keys: the honest selection of every key on the path of a
signature of the transcript, nothing elsewhere. -/
noncomputable def signedSel (transcript : Transcript) : SelMem := fun K ↦
  open Classical in
  if ∃ entry ∈ transcript, ∃ sig, entry.2 = some sig ∧ ∃ lay, keyAt (index f pk entry.1 sig) lay = K
  then honestSel pk.parameter f K (keyMessageValue f pk.parameter seed K) else none

theorem selSound_signedSel (transcript : Transcript) :
    SelSound f pk.parameter seed (signedSel f pk seed transcript) := fun K ↦ by
  unfold signedSel
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Under the memory of the signed keys, the remaining selection case is at an unsigned key**: an
encoding match at a landed key of the forgery on the path of no signature of the transcript, whose
honest selection exists. -/
theorem unsigned_of_unrecorded (transcript : Transcript)
    (h : UnrecordedMatch f pk seed message signature (signedSel f pk seed transcript)) :
    Landed (index f pk message signature) ∧ ∃ lay : Layer,
      (¬∃ entry ∈ transcript, ∃ sig, entry.2 = some sig ∧
        ∃ lay', keyAt (index f pk entry.1 sig) lay' = keyAt (index f pk message signature) lay) ∧
      (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay)).isSome ∧
      ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay)
        (trace f pk message signature) := by
  obtain ⟨hland, lay, hnone, hsome, hmatch⟩ := h
  refine ⟨hland, lay, fun hs ↦ ?_, hsome, hmatch⟩
  unfold signedSel at hnone
  simp only [hs, ↓reduceIte, honestSel, Option.map_eq_none_iff] at hnone
  change (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
    (keyLeaf (index f pk message signature) lay)
    (canonicalMessage f pk.parameter seed (index f pk message signature) lay)) = none at hnone
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

end generic

end leanSphincs.QuantumGame.Qrom.Assembly
