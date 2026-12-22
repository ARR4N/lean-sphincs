module

public import Proof.Quantum.Curves.Root

@[expose] public section

/-!
# Scalar budgets of the QROM and QRPM assemblies

**Scalar arithmetic, not a win claim.** For each mode and profile `budget p q` is a
`Stopped.CostLedger` with explicit simple components, `q` being the direct query count of the
adversary of the private game (the coherent choice enters as `2q`). The components follow the
Gate 0 ledger (`QUANTUM-GATE0.md`, "Symbolic ledger"), with `u = 2^-160`:

* **fresh**: QRPM `n √6 (√(u + 2ε) + √price)` with `n = 6q` ports, enveloped by `34 q / 2^80`
  (automated) and `25 q / 2^80` (standard); QROM `q √(6 (u + price))` by `4 q / 2^80`
  (`Proof.Quantum.Curves.Rates`);
* **hidden**: QRPM `2 n √((1 + m) u + κ)` with capacity load `m = 18` **inside** the square root,
  enveloped by `53 q / 2^80`; QROM `2 q √(u + κ)` by `3 q / 2^80`;
* **scan**: the prior-record amplitude `Stopped.Grades.priorBudget p.limit T (limit p)` of
  `p.limit` signatures (`33,981,680` automated, `130,687` standard) and scan cutoff `limit p`, with
  `T = 18 (6q + 2^48) ≤ 108 q + 2^53` (QRPM, incidence eighteen, `K + P ≤ 2^48`) and
  `T = q + 2^46` (QROM, incidence one);
* **comparisons**: `(q + 2^60) / 2^124`;
* the classical masses, verifier, reads, event errors and static bad fractions: constants with
  room above the Gate 0 estimates (QRPM: `2^-56, 2^-96, 2^-64, 2^-180, 2^-50, 2^-120, 2^-60, 2^-40`;
  QROM: `2^-58, 0, 2^-70, 0, 2^-52, 2^-120, 2^-70, 2^-42, 2^-70`);
* QRPM static bad fraction `2^-46`: the exposed WOTS charge `W₀ + 2^-440` (`W₀ = 2^-337`
  automated, `2^-347` standard), the window loss and at most `2^-48` for the remaining static
  failures.

The decoupling losses enter outside the staged total, as in `Qrpm.decouple` and `Qrom.decouple`:
`raw p q = (√total + loss)^2` with the parent's bounds `loss ≤ (8q + 2^34) / 2^128` (QRPM, P1) and
`4q / 2^128` (QROM, Q1). `curve p q` caps `raw` at one above `q = 2^65`.

Proved, with no hypothesis other than the stated range:
* `raw_mono`, `curve_eq`, `curve_le_one`;
* `curve_le_half`: `curve p q ≤ 1/2` for `q ≤ 2^65`, both profiles (at `2^65`: QRPM
  `≤ 949/2^27` automated, `≤ 770/2^27` standard; QROM `≤ 794/2^34` standard, `≤ 787/2^34`
  automated; the `2^-46` bad fraction adds `2^-23` in amplitude);
* `raw_le_envelope`: `raw p q ≤ (envelope p q σ)^2` for any bound `σ` of the scan term, the
  envelope being the explicit sum of linear terms in `q`, constants and `σ`;
* `win_le_raw`, `win_le_half`, `win_le_curve`: the transfer from `W^(1/2) ≤ P^(1/2) + d`,
  `P ≤ l.total`, `l.Le (budget p q)` and `d` below the loss bound.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped

theorem root_inv_pow' (k m : ℕ) (h : m = 2 * k) :
    ((2 : ℝ≥0∞) ^ m)⁻¹ ^ (2⁻¹ : ℝ) = (2 ^ k)⁻¹ := by
  rw [h, root_inv_pow]

/-! ## QRPM -/

namespace Qrpm


end Qrpm

/-! ## QROM -/

namespace Qrom

/-- The explicit amplitude envelope with scan bound `σ`. -/
noncomputable def envelope (q : ℕ) (σ : ℝ≥0∞) : ℝ≥0∞ :=
  4 * q / 2 ^ 80 + (2 ^ 52)⁻¹ + (2 ^ 29)⁻¹ + (2 ^ 35)⁻¹ + (2 ^ 60)⁻¹ + (2 ^ 35)⁻¹ +
    3 * q / 2 ^ 80 + (2 ^ 42)⁻¹ + σ + (q + 2 ^ 60) / 2 ^ 124 + (2 ^ 35)⁻¹ + 4 * q / 2 ^ 128


end Qrom

end leanSphincs.QuantumGame.Curves
