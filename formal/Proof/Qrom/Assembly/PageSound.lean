module

public import Proof.Quantum.StaticWave.SuccessCapped
public import Proof.Qrom.Assembly.Coordinates

@[expose] public section

/-!
# The successful replies of a journal are private signatures

A journal fitting a log (`Journal.Fits (pageValid p P w H) (pageReply p P w) j l t`) replies to
every request with its page: the assembled signature at the page's accepted cell, or a failure.
When the digest oracle `G` agrees with `H` on the trial addresses, reports every scanned digest
of every page, and the private bases `R` are the words of the memo, every successful reply of the
log is the reply of the private signer at the wired oracle (`log_sign`):

* the capped private signer at the wired oracle is the graph signer on the trial data
  (`GraphSigner.capped_sign_eq_graphSign`, the graph invariants from `Graph.dataCorrect_tab`);
* its scan is the page's scan (`grindR_congr`, `reports`), and its counters are the page's
  (`Commit.encodingsWith_congr`), so it returns the page's reply (`capped_sign_page`);
* a capped signature is the private signature (`GraphSigner.capped_sign_detached`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum.Qrom leanSphincs.Quantum.Selection
open OracleComp OracleSpec

/-- A stopped scan reads only its transcript: a read agreeing with the transcript's values on its
cells gives the same transcript. -/
theorem grindR_congr {D Y : Type} (hit : Y → Bool) {read g : D → Y} :
    ∀ ds : List D, (∀ c ∈ grindR hit g ds, read c.1 = c.2) →
      grindR hit read ds = grindR hit g ds
  | [], _ => rfl
  | d :: ds, h => by
    have hd : read d = g d := h (d, g d) (by simp [grindR])
    by_cases hh : hit (g d) = true
    · simp [grindR, hd, hh]
    · have ih := grindR_congr hit (read := read) (g := g) ds fun c hc ↦
        h c (by simp only [grindR, hh, List.mem_cons]; exact Or.inr hc)
      simp [grindR, hd, hh, ih]

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
