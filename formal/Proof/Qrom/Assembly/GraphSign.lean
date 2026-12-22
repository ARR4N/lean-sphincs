module

public import Proof.Qrom.Assembly.GraphHonest
public import Proof.Quantum.Stopped.ConcreteSign

@[expose] public section

/-!
# The honest signer reads the structural table and unaddressed inputs only

Off the structural cells (`AgreeOff`: inputs of at most 842 bytes that address no position) the
honest signer reads Keccak-256 only at the randomizer, digest and encoding inputs; everything else it
reads is a table value or a secret (`GraphHonest.finishSign_tab`). So two answer functions that
agree off the cells and have the same structural table sign alike (`sign_congr`).
-/

namespace leanSphincs.QuantumGame.Qrom.Graph

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom Stopped
open OracleComp OracleSpec

section typed

variable [Params]

/-- Two answer functions agree on every input of at most 842 bytes addressing no position. -/
def AgreeOff (f f' : QueryImpl HashSpec Id) : Prop :=
  ∀ x : HashInput, x.length ≤ 842 → posOf (address x) = none → f x = f' x

theorem agreeOff_messageDigest {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (P' : PublicParameter) (root : Digest) (m : Message) (r : Randomness) :
    f (messageDigestInput P' root m r) = f' (messageDigestInput P' root m r) := by
  have hl := messageDigestInput_length' P' root m r
  rw [hashBytes_eq] at hl
  exact h _ (by omega) (posOf_address_eq_none (by omega) fun k ↦ by omega)

theorem agreeOff_randomizer {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (prf : HashOutput) (P' : PublicParameter) (m : Message) :
    f (randomizerHashInput prf P' m) = f' (randomizerHashInput prf P' m) := by
  have hl := randomizerHashInput_length prf P' m
  rw [hashBytes_eq] at hl
  exact h _ (by omega) (posOf_address_eq_none (by omega) fun k ↦ by omega)

theorem agreeOff_encoding {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (P' : PublicParameter) (l : Layer) (t : TreeIndex) (a : LeafIndex) {x : HashInput}
    (hx : x.length = 24) :
    f (tweakableHashInput P' (.encoding l t a) x) = f' (tweakableHashInput P' (.encoding l t a) x) := by
  have hl := tweakableHashInput_length' P' (.encoding l t a) x
  rw [hashBytes_eq, hx] at hl
  exact h _ (by omega) (posOf_address_eq_none (by omega) fun k ↦ by omega)

/-- The randomizer scan reads only the digest inputs. -/
theorem eval_signDigestLoop_congr {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    {sk sk' : Seeded.SecretKey} (hp : sk.parameter = sk'.parameter) (hr : sk.root = sk'.root)
    (m : Message) (L : ℕ) (r : Randomness) :
    evalWithAnswerFn f (Seeded.signDigestLoop sk m L r : OracleComp HashSpec _) =
      evalWithAnswerFn f' (Seeded.signDigestLoop sk' m L r : OracleComp HashSpec _) := by
  rw [Stopped.eval_signDigestLoop_find, Stopped.eval_signDigestLoop_find, hp, hr]
  simp only [hashRead, agreeOff_messageDigest h]

theorem firstEncoding_congr {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f')
    (P' : PublicParameter) (l : Layer) (t : TreeIndex) (a : LeafIndex) {msg : HashInput}
    (hm : msg.length = 20) :
    ∀ n c, Prefix.firstEncoding f P' l t a msg n c = Prefix.firstEncoding f' P' l t a msg n c
  | 0, _ => rfl
  | n + 1, c => by
    have e : evalWithAnswerFn f (encode P' l t a msg (BitVec.ofNat counterBits c) :
        OracleComp HashSpec (Option Encoding)) = evalWithAnswerFn f' (encode P' l t a msg
          (BitVec.ofNat counterBits c) : OracleComp HashSpec (Option Encoding)) := by
      simp only [encode, evalWithAnswerFn_bind, eval_oracleHash, evalWithAnswerFn_pure]
      rw [agreeOff_encoding h P' l t a (by
        simp only [List.length_append, hm, bytesBE, List.length_reverse, bytesLE,
          List.length_ofFn])]
    simp only [Prefix.firstEncoding, e, firstEncoding_congr h P' l t a hm n (c + 1)]

theorem keyMessage_length (data : GraphView.PublicData) (l : Layer) (t : TreeIndex) (a : LeafIndex) :
    (data.keyMessage l t a).length = 20 := by
  unfold GraphView.PublicData.keyMessage
  split <;> simp [rootPayload, bytesLE, hashBytes_eq]

/-- The assembled signature reads only the digest and encoding inputs. -/
theorem assembled_congr {f f' : QueryImpl HashSpec Id} (h : AgreeOff f f') (P' : PublicParameter)
    (data : GraphView.PublicData) (table : HiddenGraph.Table) (m : Message) (r : Randomness) :
    GraphView.assembled f P' data table m r = GraphView.assembled f' P' data table m r := by
  have hd : evalWithAnswerFn f (messageDigest P' data.root m r : OracleComp HashSpec MessageDigest) =
      evalWithAnswerFn f' (messageDigest P' data.root m r : OracleComp HashSpec MessageDigest) := by
    simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind, eval_sequenceFin,
      eval_oracleHash, evalWithAnswerFn_pure, agreeOff_messageDigest h]
  have hk : ∀ (l : Layer) (t : TreeIndex) (a : LeafIndex) n c,
      Prefix.firstEncoding f P' l t a (data.keyMessage l t a) n c =
        Prefix.firstEncoding f' P' l t a (data.keyMessage l t a) n c :=
    fun l t a ↦ firstEncoding_congr h P' l t a (keyMessage_length data l t a)
  have he : ∀ index, GraphView.assembledEncodings f P' data index =
      GraphView.assembledEncodings f' P' data index := fun index ↦ by
    simp only [GraphView.assembledEncodings, hk]
  simp only [GraphView.assembled, hd, he]

theorem eval_sign_eq [ShakeTable] (g : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (m : Message) :
    evalWithAnswerFn g (Seeded.sign sk m : OracleComp HashSpec (Option Signature)) =
      match evalWithAnswerFn g (Seeded.signDigestLoop sk m digestAttemptLimit
          (evalWithAnswerFn g (deriveRandomizer sk.prf sk.parameter m : OracleComp HashSpec _)) :
            OracleComp HashSpec _) with
      | none => none
      | some (r, _) => evalWithAnswerFn g (Seeded.finishSign sk m r) := by
  unfold Seeded.sign
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
  cases evalWithAnswerFn g (Seeded.signDigestLoop sk m digestAttemptLimit
      (evalWithAnswerFn g (deriveRandomizer sk.prf sk.parameter m : OracleComp HashSpec _)) :
        OracleComp HashSpec _) with
  | none => rfl
  | some found => rfl

section keys

variable (Tt : HashInput → ShakeOutput) (seed : MasterSeed)

/-- The SHAKE-derived `SK.prf` of the key. -/
def prfT : HashOutput := keyPrf (shakePrefix .keys (Tt (keygenHashInput keyTag .keys seed)))

/-- Key generation with fixed functions returns the honest key at the root it computes. -/
theorem fixedKeys_snd (g : QueryImpl HashSpec Id) :
    (QuantumClassification.fixedKeys g Tt seed).2 =
      letI : ShakeTable := ⟨Tt⟩
      honestKey g seed (parT Tt seed) (evalWithAnswerFn g (Seeded.treeRoot (parT Tt seed) topLayer
        rootTree seed : OracleComp HashSpec Digest)) (prfT Tt seed) := by
  let _ : ShakeTable := ⟨Tt⟩
  have hk : evalWithAnswerFn g (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨Tt⟩) seed) = QuantumClassification.fixedKeys g Tt seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨Tt⟩)
      (Rpm.idHash g) (Rpm.idShake Tt) (Rpm.tableEvalHom g Tt) seed
  rw [← hk, Completeness.eval_keygenFromSeed_honestKey g seed _ (eval_deriveKeys g seed) _ rfl,
    keyParameter_shakePrefix]
  rfl

/-- The signer with fixed functions is the signer in the one-oracle world. -/
theorem fixedSign_eq (g : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (m : Message) :
    QuantumClassification.fixedSign g Tt sk m =
      letI : ShakeTable := ⟨Tt⟩
      evalWithAnswerFn g (Seeded.sign sk m : OracleComp HashSpec (Option Signature)) :=
  (@Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨Tt⟩)
    (Rpm.idHash g) (Rpm.idShake Tt) (Rpm.tableEvalHom g Tt) sk m).symm


end keys

end typed

/-! ## The private game -/

section profile

open Spec Private

theorem keccakOf_publicH [Params] (H : Qrom.Digests) (R : Bases) {x : Bytes} (hx : x.length ≠ 112) :
    keccakOf (withBases (Qrom.publicH H) R) x = out (H (address x)) := by
  show ofBytesLE 32 (withBases (Qrom.publicH H) R x) = _
  rw [withBases, dite_eq_right hx]
  exact ofBytesLE_bytesLE _

theorem keccakOf_input [Params] (H : Qrom.Digests) (R : Bases) (P' : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (sur : Fin maxLayerHeight → Digest) (s : Act) (v : Act → DigestResponse) :
    keccakOf (withBases (Qrom.publicH H) R) (input P' ots fts sur s v) =
      out (H (cell P' ots fts sur s v)) := by
  obtain ⟨k, -, hl⟩ := length_input P' ots fts sur s v
  exact keccakOf_publicH H R (by omega)

theorem agreeOff_publicH [Params] {H H' : Qrom.Digests} (h : ∀ z, posOf z = none → H z = H' z)
    (R : Bases) : AgreeOff (keccakOf (withBases (Qrom.publicH H) R))
      (keccakOf (withBases (Qrom.publicH H') R)) := fun x _ hz ↦ by
  by_cases hx : x.length = 112
  · show ofBytesLE 32 (withBases (Qrom.publicH H) R x) = ofBytesLE 32 (withBases (Qrom.publicH H') R x)
    rw [withBases, withBases, dite_eq_left hx, dite_eq_left hx]
  · rw [keccakOf_publicH H R hx, keccakOf_publicH H' R hx, h _ hz]

variable (p : Profile) (P : Word) (T : Table)


end profile

end leanSphincs.QuantumGame.Qrom.Graph
