module

public import Model.Costs
public import Model.Quantum.RandomPermutationModel

/-!
# Strong unforgeability (SUF-CMA) against a quantum adversary

The SUF-CMA game of a signature scheme in the quantum random permutation model (QRPM), with
`numUsers` users, each with a key generated from its own seed, the seeds sampled independently;
security bounds the adversary for every number of users from `1` to `maxUsers`.

The adversary gets every public key, makes parallel XOR superposition queries to the shared
random permutation `π` and its inverse `π⁻¹` (`width` slots per round; the direction of each slot
can be chosen in superposition, independently of the other slots), and makes classical signing
requests for any user. It wins if it returns
a user, a message, and a verifying signature that the signing oracle never returned for that user
and message on the same run.

The game returns whether the adversary wins, its depth (the number of its rounds of permutation
queries) and a count for each kind of work of the run (`QueryKind`): the adversary's signing
requests and queries of `π` and `π⁻¹`, and the calls of `π` of the honest parties. A counting mode is a set of
kinds: the work of a run in that mode is the sum of its counts of these kinds. Depth and work are
bounded separately. Security in a mode, up to depth `depth` and `maxSignings` signatures, bounds for
every adversary the probability that it wins with depth at most `depth`, with work at most `q` in
that mode and with at most `maxSignings` signing requests for the user of the forgery
(`targetSigningRequests`).

## External dependencies

Beyond `Model/Quantum/RandomPermutationModel.lean` and `Model/Costs.lean`, this module depends on:
- **VCVio**: `QuantumOracleSpec`, `QReg`, `QComp`, `QComp.act`, `QComp.pi`, `SubInstrument.relabel`.
- **Mathlib**: `ENNReal`, `Finset`, `Finset.sum`.
-/

@[expose] public section

open _root_.Quantum
open scoped ENNReal

namespace leanSphincs.Model.Quantum

/-- The kinds of work that the quantum game counts. Unlike the classical setting, the elements below do not cover all
of the adversary's resources. In particular, the depth (i.e. the number of its rounds of permutation queries) is not
part of the elements below and hence the game returns it separately. -/
inductive QueryKind where
  /-- All classical signing requests across all users, including repeats and failures. -/
  | signingRequests
  /-- Classical signing requests for the user of the forgery only. -/
  | targetSigningRequests
  /-- The adversary's queries of `π` and `π⁻¹`: `width` slots in each of its rounds. -/
  | direct
  /-- The calls of `π` of key generation, for all users. -/
  | keygen
  /-- The calls of `π` made by all signers across all signing requests. -/
  | signer
  /-- The calls of `π` of the verification of the adversary's output. -/
  | verifier
deriving DecidableEq

/-- A count for each kind of work. -/
abbrev QueryCounts := QueryKind → ℕ

/-- The work of a run in the counting mode `countingMode`: the sum of its counts of the kinds in
`countingMode`. -/
def QueryCounts.work (counts : QueryCounts) (countingMode : Finset QueryKind) : ℕ :=
  ∑ kind ∈ countingMode, counts kind

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The signing oracle of the game: a user and a message, answered classically by a signature
under the key of that user, or by `none` if the signer gives up. -/
abbrev SigningOracle (numUsers : ℕ) (Message Signature : Type) : QuantumOracleSpec.{0, 0} :=
  classicalOracle (Fin numUsers × Message) (Option Signature)

/-- An adversary against `numUsers` users: from their public keys, a quantum computation that
queries `π` and `π⁻¹` (`width` slots in parallel per round; the direction of each slot can be
chosen in superposition, independently of the other slots)
and the classical signing oracle, and returns a user, a message, and a signature. -/
abbrev Adversary (numUsers width : ℕ) (PublicKey Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    QuantumOracleComp (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)

/-- What a run of the game returns. -/
structure GameResult where
  /-- Whether the forgery verifies under the chosen user's public key and is fresh. -/
  won : Bool
  /-- The depth of the run: the number of the adversary's rounds of permutation queries. -/
  depth : ℕ
  /-- The work of the run by kind. -/
  counts : QueryCounts

/-- Every signing request and its answer, in order, including repeats and failed requests. -/
abbrev SigningLog (numUsers : ℕ) (Message Signature : Type) :=
  List ((Fin numUsers × Message) × Option Signature)

/-- The quantum counterpart of running the adversary with `countedOracles` in `Model/SufCma.lean`.
Each signing request is logged, and the signer's calls of `π` are counted. The held register can
change type at each step, so `go` carries the signing log, the depth and the signer's calls through
the program explicitly. -/
noncomputable def runAdversary {numUsers width : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (program : QuantumOracleComp
      (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)) :
    QuantumOracleComp (QuantumRandomPermutationOracles width)
      ((Fin numUsers × Message × Signature) × SigningLog numUsers Message Signature × ℕ × ℕ) :=
  go program [] 0 0
where
  go : {A : QReg} →
      QComp (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
        A UnitRegister (Fin numUsers × Message × Signature) →
      SigningLog numUsers Message Signature → ℕ → ℕ →
      QComp (QuantumRandomPermutationOracles width) A UnitRegister
        ((Fin numUsers × Message × Signature) × SigningLog numUsers Message Signature × ℕ × ℕ)
    -- Return the forgery with the final log, depth and signer's calls.
    | _, .pure forgery, log, depth, signerCalls => .pure (forgery, log, depth, signerCalls)
    -- Local operations leave the log, depth and signer's calls unchanged.
    | _, .liftBind (.prim op) next, log, depth, signerCalls =>
        .liftBind (.prim op) fun resp ↦ go (next resp) log depth signerCalls
    -- Forward all `width` slots together as one round: the depth grows by one.
    | _, .liftBind (.query (.inl port) E ℓ) next, log, depth, signerCalls =>
        .liftBind (.query (.inl port) E ℓ) fun resp ↦ go (next resp) log (depth + 1) signerCalls
    -- Sign under the requested user's key, counting the signer's calls of `π`, and log the answer
    -- even when it is `none`.
    | _, .liftBind (.query (.inr req) _ ℓ) next, log, depth, signerCalls =>
        (runClassical (withQueryCost permutationCallCost
          (scheme.sign (secretKeys req.1) req.2))).bind fun signed ↦
          -- The signer leaves the register untouched. Relabel it without measuring it
          -- to give `next` the signing port's unit register paired with the workspace.
          (QComp.act (SubInstrument.relabel ℓ)).bind fun _ ↦
            go (next ⟨signed.1⟩) (log ++ [(req, signed.1)]) depth (signerCalls + signed.2)

/-- The game: for each user, sample a seed and generate a key pair, run the adversary on all public
keys with `runAdversary`, and verify the returned forgery under the chosen user's public key, all
over the same random permutation, counting the calls of `π` of key generation, of the signers and of
the verification. A new signature on a previously signed message still counts as a
forgery. -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width : ℕ) (adversary : Adversary numUsers width PublicKey Message Signature) :
    QuantumOracleComp (QuantumRandomPermutationOracles width) GameResult := do
  -- Sample an independent seed and generate the key pair for each user, counting key generation's
  -- calls of `π`.
  let keys ← QComp.pi fun _ : Fin numUsers ↦ do
    let seed ← runProb scheme.sampleSeed
    runClassical (withQueryCost permutationCallCost (scheme.generateKeys seed))
  let publicKeys := fun user ↦ (keys user).1.1
  let secretKeys := fun user ↦ (keys user).1.2
  -- Run the adversary on all public keys, recording signing requests, the depth and the signer's
  -- calls of `π`.
  let ((user, message, signature), log, depth, signerCalls) ←
    runAdversary scheme secretKeys (adversary publicKeys)
  -- Verify the forgery under the chosen user's public key, counting the verifier's calls of `π`.
  let (verified, verifierCalls) ←
    runClassical (withQueryCost permutationCallCost
      (scheme.verify (publicKeys user) message signature))
  return {
    won := verified && decide (((user, message), some signature) ∉ log)
    depth := depth
    counts := fun kind ↦ match kind with
      | .direct => width * depth
      | .signingRequests => log.length
      | .targetSigningRequests => log.countP fun entry ↦ entry.1.1 = user
      | .keygen => ∑ user, (keys user).2
      | .signer => signerCalls
      | .verifier => verifierCalls }

/-- The advantage in the quantum random permutation model (QRPM).

The probability, over a uniform random permutation and independent user seeds, that the adversary
wins the game within these limits:
- Depth at most `depth`.
- Work at most `q` in the counting mode `countingMode`. Work of a kind outside `countingMode` is
  not charged to `q`.
- At most `maxSignings` signing requests for the user of the forgery. `maxSignings` does not limit
  the signing requests for the other users.
-/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width depth maxSignings : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers width PublicKey Message Signature) : ℝ≥0∞ :=
  runWithRandomPermutation width (forgeryGame scheme width adversary)
    {r | r.won = true ∧ r.depth ≤ depth ∧ r.counts.work countingMode ≤ q ∧
      r.counts .targetSigningRequests ≤ maxSignings}

/-- Strong unforgeability in the quantum random permutation model (QRPM).

For every number of users from `1` to `maxUsers` and every adversary making `width` parallel
superposition permutation queries per round, the adversary's `advantage` with the limits
`depth`, `q` (in `countingMode`) and `maxSignings` is at most `bound`.

With `maxUsers = 0` there is no number of users to bound, and every scheme satisfies the
definition. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers width depth maxSignings : ℕ) (countingMode : Finset QueryKind)
    (q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ adversary : Adversary numUsers width PublicKey Message Signature,
    advantage scheme width depth maxSignings countingMode q adversary ≤ bound

end leanSphincs.Model.Quantum
