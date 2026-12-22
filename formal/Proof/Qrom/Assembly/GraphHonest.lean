module

public import Proof.Qrom.Assembly.Graph
public import Proof.GraphView.Signer
public import Proof.Quantum.Classification.Fixed
public import Proof.Quantum.Codec.Honest
public import Proof.Qrom.Simulate

@[expose] public section

/-!
# The honest key from the structural table

Key generation with Keccak-256 a fixed function `f` and SHAKE256 read from a table `Tt` returns
the root of the top tree, which is the truncated table value at the top root position `rootAct`
of the structural table `tableT Tt seed` of any digest oracle `H` that answers `f` on the honest
inputs (`root_tab`). The table's secrets are read from `Tt` alone (`otsT`, `ftsT`, `surT`), never
from `f`: the table depends on the SHAKE table, not on the digest oracle. More generally the
public structural data (tree roots and paths, FORS keys and paths: `dataCorrect_tab`) and the
disclosed coordinates (chain values, FORS leaves: `coordinatesCorrect_tab`) are table values, and a
landed signature is assembled from them (`finishSign_tab`).

For the private game of `Qrom.privateWin` (both profiles): `Tg p P T` is the table at the private
material, its root is the root of the private key (`root_eq`) and the public key is `P ‖ root`
(`pk_eq`, `pk_tab`).
-/

namespace leanSphincs.QuantumGame.Qrom.Graph

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom Stopped
open OracleComp OracleSpec

section agrees

variable [Params] [ShakeTable] (f : QueryImpl HashSpec Id) (P : PublicParameter)
  (seed : MasterSeed) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
  (H : Address → DigestResponse)


/-- The boundary of any labels at the seed's surrogates holds the surrogates. -/
theorem boundaryCorrect_labels :
    GraphCorrectness.BoundaryCorrect P seed (labels (GraphCorrectness.surrogates P seed) v) := by
  intro pos val hb
  have hna := boundary_inactive _ pos val hb
  simp only [labels, dite_eq_right hna]
  exact initialLabels_boundary _ pos val hb

end agrees

section typed

variable [Params] (Tt : HashInput → ShakeOutput) (seed : MasterSeed)

/-- The public parameter of the key: the first bytes of the key derivation. -/
def parT : PublicParameter := keyParameter (Tt (keygenHashInput keyTag .keys seed))

/-- The chain starts, read from the SHAKE table. -/
def otsT : Layer → TreeIndex → LeafIndex → ChainIndex → Digest := fun l t a i ↦
  secretOf i.val (Tt (keygenHashInput (parT Tt seed) (.ots l t a) seed))

/-- The FORS leaf secrets, read from the SHAKE table. -/
def ftsT : ForsSecrets := fun idx κ lf ↦
  secretOf lf.val (Tt (keygenHashInput (parT Tt seed) (.fors idx κ) seed))

/-- The surrogates of the top layer, read from the SHAKE table. -/
def surT : Fin maxLayerHeight → Digest :=
  letI : ShakeTable := ⟨Tt⟩
  GraphCorrectness.surrogates (parT Tt seed) seed


/-- The root of the top layer's tree. -/
def rootPos : Position :=
  GraphCorrectness.treePosition topLayer rootTree (layerHeight topLayer) (layerHeight_le _)
    ⟨0, Nat.two_pow_pos _⟩

theorem active_rootPos : active rootPos := by
  have h := GraphCorrectness.spinePosition_active (layerHeight topLayer)
    (Completeness.keptHeight_le topLayer) (layerHeight_le _)
  have e : (⟨0, Nat.two_pow_pos _⟩ : LeafIndex) =
      ⟨spineIndex (layerHeight topLayer), (GraphCorrectness.spineIndex_range _
        (Completeness.keptHeight_le topLayer) (layerHeight_le _)).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩ :=
    Fin.ext (by simp [spineIndex])
  rw [rootPos, e]
  exact h

/-- The root position, retained. -/
def rootAct : Act := ⟨rootPos, active_rootPos⟩

section agree

variable (f : QueryImpl HashSpec Id) (H : Address → DigestResponse)
  (hf : ∀ s v, f (input (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v) =
    out (H (cell (parT Tt seed) (otsT Tt seed) (ftsT Tt seed) (surT Tt seed) s v)))


theorem otsSecrets_eq : letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.otsSecrets f (parT Tt seed) seed = otsT Tt seed := by
  let _ : ShakeTable := ⟨Tt⟩
  funext l t a i
  exact Completeness.otsSecret_eq f (parT Tt seed) l t a seed i

theorem ftsSecrets_eq : letI : ShakeTable := ⟨Tt⟩
    GraphCorrectness.ftsSecrets f (parT Tt seed) seed = ftsT Tt seed := by
  let _ : ShakeTable := ⟨Tt⟩
  funext idx κ lf
  exact Completeness.forsSecretValue_eq f (parT Tt seed) idx κ seed lf


end agree

end typed

/-! ## The private game -/

section profile

open Spec Private

/-- A byte-level hash of 32-byte outputs as the proofs' Keccak-256 table. -/
def keccakOf [Params] (G : Hash) : QueryImpl HashSpec Id := fun x ↦ ofBytesLE 32 (G x)

/-- The private expansion material as the proofs' SHAKE256 table. -/
def shakeOf [Params] (P : Word) (T : Table) : HashInput → ShakeOutput :=
  fun x ↦ ofBytesLE shakeBytes (expansion P zeros T x shakeBytes)

theorem resize_take (x : Bytes) {l n : ℕ} (h : l ≤ n) : (resize x n).take l = resize x l := by
  simp only [resize, List.take_append, List.take_take, List.length_take, List.take_replicate,
    Nat.min_eq_left h]
  congr 2
  omega

/-- The private hashes are the two fixed functions `keccakOf`, `shakeOf`. -/
theorem hashesAgree [Params] {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word) (T : Table) :
    HashesAgree (hashes G P zeros T) (keccakOf G) (shakeOf P T) := by
  refine ⟨fun x ↦ (bytesLE_ofBytesLE (len x)).symm, fun x l hl ↦ ?_⟩
  show expansion P zeros T x l =
    (bytesLE shakeBytes (ofBytesLE shakeBytes (expansion P zeros T x shakeBytes))).take l
  have hlen : (expansion P zeros T x shakeBytes).length = shakeBytes := length_resize ..
  rw [bytesLE_ofBytesLE hlen, expansion, expansion, resize_take _ hl]

variable (p : Profile) (P : Word) (T : Table)


/-- The root bytes of a table assignment: the low 20 bytes at the top root position. -/
noncomputable def rootV (v : @Act p.params → DigestResponse) : Bytes :=
  (bytesLE 32 (out (v (@rootAct p.params)))).take 20


/-- **The public key of the private game** is `P ‖ root`, for every bases. -/
theorem pk_eq {G : Hash} (len : ∀ x, (G x).length = 32) (R : Bases) :
    (detached p G P T R).pk = P.toList ++ Stopped.root p G P T := by
  let _ : Params := p.params
  have hH := hashesAgree (length_withBases len R) P T
  obtain ⟨hkey, -, hP, -⟩ := Stopped.key_spec p len P T R
  rw [leanSphincs.Quantum.Codec.keygen_seed hH zeros] at hkey
  show (Gen.keygen (hashes (withBases G R) P zeros T) zeros.toList p.b).run.1 = _
  rw [leanSphincs.Quantum.Codec.keygen_seed hH zeros, Stopped.root, ← hP, ← hkey]
  rfl


end profile

end leanSphincs.QuantumGame.Qrom.Graph
