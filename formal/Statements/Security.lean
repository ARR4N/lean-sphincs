module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Spec.VerifyAccept
public import Proof.Transfer.OneUser
public import Proof.Transfer.Users
public import Proof.Transfer.VerifierMode
public import Proof.MultiUser.Main

@[expose] public section

/-!
# leanSPHINCS: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`) with up to `maxUsers` users: the game counts the work of a
run by kind, a counting mode says which kinds are charged to the adversary, and a list of bounds caps
the work in other modes. Every theorem here has one bound: on `signTarget`, the signing requests for
the user of the forgery. The first two theorems are for one user, in the mode `{direct, verifier}`:
the adversary's own calls of `π` and `π⁻¹` and the calls of `π` of the final verification are
charged; key generation and the signer are not. The next two are for up to `2^k` users, with `k` bits
less, in the mode `{direct, keygen, signer, verifier}`, which also charges key generation and the
signer. The last two are for up to `2^10`, `2^20`, `2^30` and `2^40` users, in the mode
`{direct, sign, verifier}`, which charges the adversary's own calls, its signing requests (one unit
each) and the final verification.
-/

namespace leanSphincs

open Model

/-- The standard profile has 159 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 130,687 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and those
of the final verification, is at most `q · 2^-159`. -/
theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 130_687)])
      (mode := {.direct, .verifier})
      (securityBits := 159) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
      (Spec.verify_accept_calls .standard) le_rfl

/-- The automated profile has 159 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 33,981,680 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and
those of the final verification, is at most `q · 2^-159`. -/
theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 33_981_680)])
      (mode := {.direct, .verifier})
      (securityBits := 159) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
      (Spec.verify_accept_calls .automated) le_rfl

/-- The standard profile has `159 - k` bits of security for up to `2^k` users in the counting mode
`{direct, keygen, signer, verifier}`: for every number of users from 1 to `2^k`, every adversary and
every `q ≥ 1`, the probability that the adversary forges for a user to which it made at most 130,687
signing requests, with at most `q` calls of `π` and `π⁻¹` in all (its own, those of key generation,
those of the signer and those of the final verification), is at most `q · 2^-(159 - k)`. -/
theorem multiUserUnforgeabilityStandardUsers (k : ℕ) :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ k)
      (bounds := [({.signTarget}, 130_687)])
      (mode := {.direct, .keygen, .signer, .verifier})
      (securityBits := 159 - k) :=
  Transfer.stronglyUnforgeable_users _ (by decide)
    (Transfer.SingleUser.stronglyUnforgeable_mono_mode _ (by decide) <|
      stronglyUnforgeable_directVerifier
        (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
        (Spec.verify_accept_calls .standard) le_rfl)
    k _ le_rfl

/-- The automated profile has `159 - k` bits of security for up to `2^k` users in the counting mode
`{direct, keygen, signer, verifier}`: for every number of users from 1 to `2^k`, every adversary and
every `q ≥ 1`, the probability that the adversary forges for a user to which it made at most
33,981,680 signing requests, with at most `q` calls of `π` and `π⁻¹` in all (its own, those of key
generation, those of the signer and those of the final verification), is at most
`q · 2^-(159 - k)`. -/
theorem multiUserUnforgeabilityAutomatedUsers (k : ℕ) :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ k)
      (bounds := [({.signTarget}, 33_981_680)])
      (mode := {.direct, .keygen, .signer, .verifier})
      (securityBits := 159 - k) :=
  Transfer.stronglyUnforgeable_users _ (by decide)
    (Transfer.SingleUser.stronglyUnforgeable_mono_mode _ (by decide) <|
      stronglyUnforgeable_directVerifier
        (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
        (Spec.verify_accept_calls .automated) le_rfl)
    k _ le_rfl

/-- The standard profile has 154, 148, 144 and 140 bits of security for up to `2^10`, `2^20`,
`2^30` and `2^40` users in the counting mode `{direct, sign, verifier}`: for every number of users
up to the bound, every adversary and every `q ≥ 1`, the probability that the adversary forges for a
user to which it made at most 130,687 signing requests, with its own calls of `π` and `π⁻¹`, its
signing requests (for all users) and the calls of `π` of the final verification at most `q` in all,
is at most `q · 2^-bits`. -/
theorem multiUserUnforgeabilityStandardSignMode :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 10)
      (bounds := [({.signTarget}, 130_687)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 154) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 20)
      (bounds := [({.signTarget}, 130_687)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 148) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 30)
      (bounds := [({.signTarget}, 130_687)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 144) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40)
      (bounds := [({.signTarget}, 130_687)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 140) :=
  ⟨MultiUser.stronglyUnforgeable_standard_users10, MultiUser.stronglyUnforgeable_standard_users20,
    MultiUser.stronglyUnforgeable_standard_users30, MultiUser.stronglyUnforgeable_standard_users40⟩

/-- The automated profile has 155, 151, 147 and 144 bits of security for up to `2^10`, `2^20`,
`2^30` and `2^40` users in the counting mode `{direct, sign, verifier}`: for every number of users
up to the bound, every adversary and every `q ≥ 1`, the probability that the adversary forges for a
user to which it made at most 33,981,680 signing requests, with its own calls of `π` and `π⁻¹`, its
signing requests (for all users) and the calls of `π` of the final verification at most `q` in all,
is at most `q · 2^-bits`. -/
theorem multiUserUnforgeabilityAutomatedSignMode :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 10)
      (bounds := [({.signTarget}, 33_981_680)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 155) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 20)
      (bounds := [({.signTarget}, 33_981_680)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 151) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 30)
      (bounds := [({.signTarget}, 33_981_680)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 147) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40)
      (bounds := [({.signTarget}, 33_981_680)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 144) :=
  ⟨MultiUser.stronglyUnforgeable_automated_users10, MultiUser.stronglyUnforgeable_automated_users20,
    MultiUser.stronglyUnforgeable_automated_users30, MultiUser.stronglyUnforgeable_automated_users40⟩

end leanSphincs
