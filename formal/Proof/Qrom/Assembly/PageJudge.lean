module

public import Proof.Qrom.Assembly.PageSound

@[expose] public section

/-!
# The judge's classical hypotheses from the journal

Under the hypotheses of `log_sign` (a journal fitting the log, `G` agreeing with `H` on the trial
addresses, reporting every scanned digest, the bases being the memo's words), a committed `H` and
the installed invariant `Deploy.Installed p P w j.batches`, the classical hypotheses of
`judge_mem_badH` hold at the registry's sets: the exempt cells are `visited p P w j`, the selection
memory is `selected p P w H`, the hard cells are `installed p P w j`, the static cells are
`staticAt p P w`, and the judge's event lies in `Staged.event p P w H j j.seen`.

* `hlog_page`: the successful log entries are the private signer's (`log_sign`);
* `fits_page`, `hard_page`: hardwired cells are honest cells with their table values, and the
  installed rows are hardwired (from `Deploy.Installed`);
* `chain_page`, `fleaf_page`: installed chain cells lie at or above the honest digit, installed
  FORS leaves are disclosed by the transcript;
* `sel_page`: the selection memory is the honest selection of every active key;
* `static_page`: no static trial cell read off the honest cells hits its encoding target;
* `exempt_page`: a visited digest cell of a landed pair is a signed pair (`Page.hit_of_mem`);
* `event_of_judge`: the judge's event at the transcript's kept disclosures lies in `Staged.event`
  at the journal's disclosed views `j.seen`;
* `judge_event`: **the judge's verdict lands in `Staged.event`**, from the register-level
  hypotheses of `judge_mem_badH` only (acceptance, held trace, reads off the honest cells).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Graph TargetAssignment
  leanSphincs.Quantum.Fibers leanSphincs.Quantum.Selection Security.PrunedGraph
  Security.GraphCorrectness Security.QuantumClassification SignatureWitness
  leanSphincs.Quantum.Codec
open OracleComp OracleSpec

/-! ## Generic facts -/

theorem truncate_eq_outputDigest [Params] (y : HashOutput) :
    truncateMessageDigest (fun _ ↦ y) = leanSphincs.Quantum.Fibers.outputDigest y := by
  unfold truncateMessageDigest leanSphincs.Quantum.Fibers.outputDigest
  congr 1
  have h1 := digestValue_mod (fun _ : DigestCall ↦ y)
  have h2 := digestValue_lt (fun _ : DigestCall ↦ y)
  rw [Security.digestCalls_eq_one, Nat.mul_one] at h2
  rw [Nat.mod_eq_of_lt h2] at h1
  exact h1

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
