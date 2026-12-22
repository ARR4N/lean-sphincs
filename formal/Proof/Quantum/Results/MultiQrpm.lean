module

public import Proof.Qrpm.Multi.Instances
public import Proof.Qrpm.Multi.Tables.Work
public import Proof.Qrpm.Multi.Closed
import Proof.Qrpm.Multi.Security
import Proof.Quantum.Multi.Compare

/-! # Coherent bounds at depth `q` with the signing requests across all users at most `B` -/

@[expose] public section

namespace leanSphincs.QuantumEstimates

open QuantumGame Spec
open scoped ENNReal

/-- Separate-budget coherent polynomial bound covering `2^40` users each signing up to `p.limit`,
valid for every width `P` and depth `q`. -/
theorem separateCoherent (p : Profile) (P q B : ℕ) (hB : B ≤ 2^40 * p.limit)
    (a : Multi.Adversary (2^40) P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q B p.limit a ≤ Multi.Qrpm.separateBound p P q :=
  (Multi.rpmSecure_widen p (Multi.Qrpm.secure p (2^40) B (2*P) hB) q a).trans
    (Multi.Qrpm.separate_closed p)

/-- Separate-budget `1/2` bound at depth `q ≤ 2^40` covering `2^40` users each signing up to
`p.limit`. -/
theorem separateCoherent_half (p : Profile) (P q B : ℕ) (hB : B ≤ 2^40 * p.limit)
    (hq : q ≤ 2^40) (hw : P * q ≤ 2^Multi.Qrpm.depth40Exp p)
    (a : Multi.Adversary (2^40) P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q B p.limit a ≤ 1 / 2 :=
  (Multi.rpmSecure_widen p (Multi.Qrpm.secure p (2^40) B (2*P) hB) q a).trans
    (Multi.Qrpm.curve_depth40_half_coherent_separate p hB hq hw)

end leanSphincs.QuantumEstimates
