module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanSPHINCS: quantum strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/Quantum/SufCma.lean`) in the quantum random permutation model (QRPM):
one uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing,
verification, and the adversary. Each quantum round queries `P` parallel slots with XOR responses;
the direction (forward or inverse) of each slot can be chosen in superposition, independently of
the other slots. Signing requests are classical.

All four theorems use the counting mode `{.signingRequests}`.

- At width `P` and depth at most `d`, the adversary makes at most `P * d` queries of `π` and `π⁻¹`.
- `q = maxUsers * maxSignings` limits classical signing requests across all users, including
  repeats and failures. Only these requests count toward `q`.
- `maxSignings` limits requests for the forged user. When `maxUsers = 1`, both limits have the
  same value and cover the same requests.

See `SECURITYMODEL.md` for the security model summary.

Each theorem below has two parts: a general bound for all `P` and `d`, and a bound of `1/2` under
explicit limits on `d` and on `P · d`. The second part is a statement of its own: it need not follow
from the first part.
-/

@[expose] public section

namespace leanSphincs

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for the `standard` profile.

- The adversary makes at most 130,687 classical signing requests and at most `d` rounds of
  `P` parallel superposition queries to `π` or `π⁻¹`.
- The general bound holds for all `(P, d)`. The `1/2` guarantee holds when `d ≤ 2^40` and
  `P * d ≤ 2^108`. -/
theorem qrpmUnforgeabilityStandard (P d : ℕ) :
    -- General bound for all widths `P` and depths `d`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (depth := d) (maxSignings := 130_687)
      (countingMode := {.signingRequests}) (q := 130_687)
      (((5400 * P * d ^ 2 + 3456 * P * d * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `d ≤ 2^40`
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (depth := d) (maxSignings := 130_687)
        (countingMode := {.signingRequests}) (q := 130_687) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityStandard_proof P d

/-- Single-user QRPM strong unforgeability for the `automated` profile.

- The adversary makes at most 33,981,680 classical signing requests and at most `d` rounds of
  `P` parallel superposition queries to `π` or `π⁻¹`.
- The general bound holds for all `(P, d)`. The `1/2` guarantee holds when `d ≤ 2^40` and
  `P * d ≤ 2^107`. -/
theorem qrpmUnforgeabilityAutomated (P d : ℕ) :
    -- General bound for all widths `P` and depths `d`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (depth := d) (maxSignings := 33_981_680)
      (countingMode := {.signingRequests}) (q := 33_981_680)
      (((7776 * P * d ^ 2 + 3456 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `d ≤ 2^40`
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (depth := d) (maxSignings := 33_981_680)
        (countingMode := {.signingRequests}) (q := 33_981_680) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityAutomated_proof P d

/-- Multi-user QRPM strong unforgeability for the `standard` profile: with up to `2^40` users, at
most 130,687 classical signing requests for the forged user, at most `2^40 * 130_687` classical
signing requests across all users, and depth `d` with `P` parallel superposition `π`/`π⁻¹` slots
per round, gives a general upper bound for all `(P, d)` and a `1/2` guarantee at `d ≤ 2^40`,
`P * d ≤ 2^91`.

For one user, `qrpmUnforgeabilityStandard` is stronger: every term of its general bound is smaller
(the additive one is `3 / 2^56` instead of `1 / 2^12`), and its `1/2` part holds up to
`P * d ≤ 2^108` instead of `2^91`. -/
theorem multiUserQrpmUnforgeabilityStandard (P d : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 130_687

    -- General bound for all widths and depths, every user signing up to its limit
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := maxUsers) (width := P) (depth := d) (maxSignings := maxSignings)
      (countingMode := {.signingRequests}) (q := maxUsers * maxSignings)
      (((768_759_040 * P * d ^ 2 + 155_526 * P * d * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee at depth `d ≤ 2^40`, every user signing up to its limit
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := maxUsers) (width := P) (depth := d) (maxSignings := maxSignings)
        (countingMode := {.signingRequests}) (q := maxUsers * maxSignings) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityStandard_proof P d

/-- Multi-user QRPM strong unforgeability for the `automated` profile: with up to `2^40` users, at
most 33,981,680 classical signing requests for the forged user, at most `2^40 * 33_981_680` classical
signing requests across all users, and depth `d` with `P` parallel superposition `π`/`π⁻¹` slots
per round, gives a general upper bound for all `(P, d)` and a `1/2` guarantee at `d ≤ 2^40`,
`P * d ≤ 2^94`.

For one user, `qrpmUnforgeabilityAutomated` is stronger: every term of its general bound is smaller
(the additive one is `3 / 2^56` instead of `1 / 2^12`), and its `1/2` part holds up to
`P * d ≤ 2^107` instead of `2^94`. -/
theorem multiUserQrpmUnforgeabilityAutomated (P d : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 33_981_680

    -- General bound for all widths and depths, every user signing up to its limit
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := maxUsers) (width := P) (depth := d) (maxSignings := maxSignings)
      (countingMode := {.signingRequests}) (q := maxUsers * maxSignings)
      (((69_234_809 * P * d ^ 2 + 155_526 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee at depth `d ≤ 2^40`, every user signing up to its limit
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := maxUsers) (width := P) (depth := d) (maxSignings := maxSignings)
        (countingMode := {.signingRequests}) (q := maxUsers * maxSignings) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityAutomated_proof P d

end leanSphincs
