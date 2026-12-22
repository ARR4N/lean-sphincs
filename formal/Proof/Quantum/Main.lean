module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Multi.Padding
import Proof.Quantum.Results.ModelBridge
import Proof.Quantum.Results.ParallelQrpm
import Proof.Quantum.Results.MultiQrpm

/-!
# Coherent permutation bounds for the scheme

The model counts only successful runs within the specified depth and budgets. Transport their mass
to one of the two coherent experiments before applying either the polynomial estimate or its
sharper work threshold. The one-key case uses the tighter single-key estimate.
-/

@[expose] public section

namespace leanSphincs.Proof.Quantum

open QuantumGame QuantumEstimates
open scoped ENNReal

private theorem single (p : Spec.Profile) (P d : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Parallel.Adversary P Parallel.RpmC, Parallel.rpmChoiceWinWithin p d p.limit a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) 1 P d p.limit {.signingRequests} p.limit b := by
  intro n hn hu
  obtain rfl := Nat.le_antisymm hu hn
  intro a
  rw [ModelBridge.advantage_one]
  exact h _

private theorem many (p : Spec.Profile) (P d B : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Multi.Adversary (2^40) P Parallel.CoherentPermutationPorts,
      Multi.rpmChoiceWinWithin p d B p.limit a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) (2^40) P d p.limit {.signingRequests} B
      b := by
  intro n _ hu a
  rw [ModelBridge.advantage_eq]
  obtain ⟨padded, he⟩ := Multi.rpmChoiceWinWithin_pad p d B p.limit hu (ModelBridge.translate a)
  exact he.le.trans (h padded)

theorem qrpmUnforgeabilityStandard_proof (P d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (depth := d) (maxSignings := 130_687)
      (countingMode := {.signingRequests}) (q := 130_687)
      (((5400 * P * d ^ 2 + 3456 * P * d * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (depth := d) (maxSignings := 130_687)
        (countingMode := {.signingRequests}) (q := 130_687) (1 / 2)) := by
  constructor
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    exact single .standard P d (parallelRpmChoiceWin_standard_closed P d)
  · intro hd hw
    rw [one_div]
    exact single .standard P d (parallelRpmChoiceWin_depth40_half .standard P d hd hw)

theorem qrpmUnforgeabilityAutomated_proof (P d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (depth := d) (maxSignings := 33_981_680)
      (countingMode := {.signingRequests}) (q := 33_981_680)
      (((7776 * P * d ^ 2 + 3456 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (depth := d) (maxSignings := 33_981_680)
        (countingMode := {.signingRequests}) (q := 33_981_680) (1 / 2)) := by
  constructor
  · push_cast
    exact single .automated P d (parallelRpmChoiceWin_automated_closed P d)
  · intro hd hw
    rw [one_div]
    exact single .automated P d (parallelRpmChoiceWin_depth40_half .automated P d hd hw)

theorem multiUserQrpmUnforgeabilityStandard_proof (P d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40) (width := P) (depth := d) (maxSignings := 130_687)
      (countingMode := {.signingRequests}) (q := 2 ^ 40 * 130_687)
      (((768_759_040 * P * d ^ 2 + 155_526 * P * d * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (depth := d) (maxSignings := 130_687)
        (countingMode := {.signingRequests}) (q := 2 ^ 40 * 130_687) (1 / 2)) := by
  constructor
  · exact many .standard P d (2 ^ 40 * 130_687)
      (separateCoherent .standard P d (2 ^ 40 * 130_687) le_rfl)
  · intro hd hw
    exact many .standard P d (2 ^ 40 * 130_687)
      (separateCoherent_half .standard P d (2 ^ 40 * 130_687) le_rfl hd hw)

theorem multiUserQrpmUnforgeabilityAutomated_proof (P d : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40) (width := P) (depth := d) (maxSignings := 33_981_680)
      (countingMode := {.signingRequests}) (q := 2 ^ 40 * 33_981_680)
      (((69_234_809 * P * d ^ 2 + 155_526 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (depth := d) (maxSignings := 33_981_680)
        (countingMode := {.signingRequests}) (q := 2 ^ 40 * 33_981_680) (1 / 2)) := by
  constructor
  · apply many .automated P d (2 ^ 40 * 33_981_680)
    simpa only [Multi.Qrpm.separateBound, Multi.Qrpm.separateCoeff, Stopped.limit, mul_one] using
      separateCoherent .automated P d (2 ^ 40 * 33_981_680) le_rfl
  · intro hd hw
    exact many .automated P d (2 ^ 40 * 33_981_680)
      (separateCoherent_half .automated P d (2 ^ 40 * 33_981_680) le_rfl hd hw)

end leanSphincs.Proof.Quantum
