# Security model

How the security theorems of `Statements/Security.lean` are stated: the game of `Model/SufCma.lean`, what counts
as the adversary's work, and the theorems for one and for many users.

## The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user and a message and answers with a signature of the message under that user's
secret key, or with nothing if the signer gives up. At the end it outputs a user, a message and a signature. It wins
if the signature verifies under that user's public key and the signing oracle never returned this signature for this
user and message. The game counts the work of a run by kind (`QueryKind`): the signing requests (`sign`), the
signing requests for the user of the forgery (`signTarget`, written `q_Target`), the adversary's own calls of `π` and `π⁻¹`
(`direct`), the calls of `π` of key generation (`keygen`), of the signer (`signer`) and of the verification of the
forgery (`verifier`); `sign`, `keygen` and `signer` are summed over all users.

A counting mode is a set of kinds; the work of a run in a mode is the sum of its counts of these kinds.
`StronglyUnforgeable scheme maxUsers bounds mode k` says: for every number of users from 1 to `maxUsers`, every
adversary and every `q ≥ 1`, the probability that the adversary wins with work at most `q` in the counting mode
`mode` and with work at most `b` in the counting mode `m` for each pair `(m, b)` in the list `bounds` is at most
`q / 2^k`. All these bounds are part of the event, so the definition covers every adversary, also one that exceeds
them on runs that it loses. The mode `mode` is the one charged to `q`; the pairs in `bounds` are fixed limits. All
security theorems have `bounds = [({signTarget}, limit)]`, with the signing limit of the profile (130,687 for
`standard`, 33,981,680 for `automated`): the signing limit applies only to the user of the forgery. Signing requests
for the other users are not limited, and in a mode that counts neither `sign` nor `signer` they are not charged
either. The one-user theorems `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` are the case
`maxUsers = 1`.

`signTarget` counts every signing request for the user of the forgery, including repeated requests and requests
that return no signature. It does not count distinct messages or returned signatures. The reference signer and
verifier do not enforce the signing limits. The theorems are for a classical adversary in the random permutation
model: they give no bound for a quantum adversary or for Keccak-f[1600] itself.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorems use their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the
random permutation oracle (`π` and `π⁻¹`), and also the 920 calls to `π` that are needed to verify the forgery (see
`QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 920) / 2^159`.

## The multi-user theorems

`multiUserUnforgeabilityStandardUsers k` and `multiUserUnforgeabilityAutomatedUsers k` (`Statements/Security.lean`)
give `159 − k` bits for up to `2^k` users, in the counting mode `{direct, keygen, signer, verifier}`: `q` counts the
adversary's calls of `π` and `π⁻¹`, and the calls of `π` of key generation (of all users), of the signer (for all
users) and of the verification of the forgery.

The loss of `k` bits is not tight. `multiUserUnforgeabilityStandardSignMode` and
`multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`) come from a direct proof for many users
instead, which follows the random-oracle analysis of
[`b-wagn/sphincs-multi-user-fv`](https://github.com/b-wagn/sphincs-multi-user-fv) (`Proof/MultiUser/`). They give
154, 148, 144 and 140 bits (standard) and 155, 151, 147 and 144 bits (automated) for up to `2^10`, `2^20`, `2^30`
and `2^40` users. Their counting mode is `{direct, sign, verifier}`: `q` counts the adversary's calls of `π` and
`π⁻¹`, its signing requests for all users (one unit each, not the signer's calls) and the calls of `π` of the
verification of the forgery. The signing requests have to be charged: the transfer from the random permutation to
two random oracles (Keccak-256 and SHAKE256) loses `Q² / 2^509` for `Q` calls of `π` and `π⁻¹` in all, including
those of key generation and of the signer, so the number of signatures must be bounded by the work. As before,
only the requests for the user of the forgery are limited (130,687 or 33,981,680); the other users sign as often
as the adversary asks.

In the random-oracle model, for `N` users and `qH` hash calls (the adversary's own and the 900 of verification),
the forgery probability is at most (`MultiUser.muRomBound`, `Reduction/ForgeryBound.lean`)

    qH · (coverMax + 6 / 2^160 + 2N / 2^256) + N (N − 1) / 2 · (1 / 2^256 + (2 · hashes + 1 + 4 qH) / 2^320),

where `hashes ≤ 2^62 + 2^58` counts the hashes of a key and `coverMax` is the expected largest fraction, over the
`N` users, of the digests that are covered by the FORS openings of that user's own signatures, at most 130,687 or
33,981,680 each. The kernel checks an upper bound on `coverMax` for each number of users from a table of moments
of the FORS cover (`Proof/MultiUser/Parameters/`). The terms `6 / 2^160` (collisions and guesses of 160-bit
hashes) cap the bits at about 157 even for few users, so for one user the one-user theorems with 159 bits remain
the stronger ones. For many users the direct proof loses much less than the guessing reduction: at `2^20` users
148 or 151 bits instead of 139, at `2^40` users 140 or 144 instead of 119.

## One profile for all users

The game runs one `scheme`, so all users use the same profile: all users are `standard`, or all are `automated`.
The definition does not cover a mix of users of both profiles that share the same permutation (Keccak-f).

### Why one profile suffices

Security for a mix of profiles follows from security for each profile alone by a generic reduction. Take an
adversary `A` against users of both profiles. For each profile, a reduction plays the game for that profile alone.
It forwards the public keys and signing requests of that profile's users. It simulates the users of the other
profile honestly: it generates their keys and answers their signing requests itself, with the shared random
permutation. When `A` forges for a user of the reduction's profile, the reduction outputs the same forgery and wins
with the same signing requests for that user; otherwise it outputs any forgery. Each profile keeps its own signing
limit (130,687 for `standard`, 33,981,680 for `automated`), and each reduction is held to the limit of its profile.
So the advantage of `A` is at most the sum of the two reductions' advantages. If the profiles give `k₁` and `k₂`
bits of security and each reduction does at most `q` work, the sum is at most
`q / 2^k₁ + q / 2^k₂ ≤ q / 2^(min(k₁, k₂) − 1)`. That is at least `min(k₁, k₂) − 1` bits.

This holds if the costs of the simulation, the key generation and signing for the other profile's users, are
included in the query budget, that is, if the counting mode of the mixed game counts them. Otherwise, a reduction
does more work than `A`, and these costs incur an additional security loss. For signing, this loss is bounded
only if the mode counts the signing requests or the signer's calls: otherwise `A` can make any number of signing
requests for the users of the other profile at no cost, and each of them costs the reduction the signer's calls.

So it suffices to prove multi-user security for each profile separately, and a generic composition lemma, without
complicating the underlying security proofs. This is a sketch: the composition lemma is not formalized yet.

## BUFF properties not covered
We define and prove strong unforgeability but none of the [BUFF properties](https://eprint.iacr.org/2020/1525).
We do not make any claims about security of the scheme with respect to such properties. For instance, an attacker can
use a collision search to break MBS (one of the BUFF properties) with effort significantly below `2^100`. Applications
that need such properties must get them in another way, e.g., by applying the paper's BUFF transform.