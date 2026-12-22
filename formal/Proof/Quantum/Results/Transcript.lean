module

public import Proof.Quantum.Results.Pack

/-! # Freshness and signing budgets on a single run

Reassociating a signing entry preserves the exact replay test and the number of attempts
for the forged user. The transcript length counts all attempts, including failed ones.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

variable {n : ℕ}

/-- Use the game's abstract message and signature equality tests for transcript membership. -/
def freshAnswer {M S : Type} [DecidableEq M] [DecidableEq S]
    (f : Fin n × M × S) (log : Model.Quantum.SigningLog n M S) : Bool :=
  decide (((f.1, f.2.1), some f.2.2) ∉ log)

/-- Evaluate the model's forgery test, depth and counters of the adversary's work on the recorded
run of an adversary of width `P`. The honest parties' calls of `π` are left at zero. -/
def judge (P : ℕ) (h : Multi.Honest n) (r : Run n) : Model.Quantum.GameResult :=
  ⟨(h r.1.1).verify r.1.2 && freshAnswer r.1 r.2.1, r.2.2.1,
    fun kind ↦ match kind with
      | .direct => P * r.2.2.1
      | .signingRequests => r.2.1.length
      | .targetSigningRequests => r.2.1.countP fun entry ↦ decide (entry.1.1 = r.1.1)
      | .keygen | .signer | .verifier => 0⟩

/-- A result of the game with the honest parties' calls of `π` set to zero. -/
def forget (r : Model.Quantum.GameResult) : Model.Quantum.GameResult :=
  ⟨r.won, r.depth, fun kind ↦ match kind with
    | .keygen | .signer | .verifier => 0
    | kind => r.counts kind⟩

private theorem won_iff (P : ℕ) (h : Multi.Honest n) (r : Run n) :
    (judge P h r).won = true ↔ Multi.wins h (Multi.resultOutput (pack r)) := by
  simp only [judge, freshAnswer, Bool.and_eq_true, decide_eq_true_iff, Multi.wins, Multi.resultOutput, pack]
  exact and_congr Iff.rfl (not_congr (List.mem_map_of_injective
    (Equiv.prodAssoc (Fin n) Req Resp).injective (l := r.2.1)
    (a := ((r.1.1, r.1.2.1), some r.1.2.2))).symm)

private theorem userCount_pack (P : ℕ) (h : Multi.Honest n) (r : Run n) :
    Multi.userCount (pack r).1.1.1 (pack r) = (judge P h r).counts .targetSigningRequests := by
  rw [Multi.userCount, ← List.countP_eq_length_filter, pack, List.countP_map]
  rfl

/-- Both games bound the depth by `q`, count all attempts toward `B` and only the forged user's
attempts toward `s`. -/
theorem test_iff (P : ℕ) (h : Multi.Honest n) (s B q : ℕ) (r : Run n) :
    ((judge P h r).won = true ∧ (judge P h r).depth ≤ q ∧
      (judge P h r).counts .signingRequests ≤ B ∧ (judge P h r).counts .targetSigningRequests ≤ s) ↔
    Multi.winsWithin h q B s (pack r) := by
  rw [won_iff P, Multi.winsWithin, userCount_pack P h]
  rfl

end leanSphincs.QuantumGame.ModelBridge
