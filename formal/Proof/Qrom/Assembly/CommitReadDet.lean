module

public import Proof.Qrom.Assembly.CommitReadMoves
public import Proof.Qrom.Assembly.CommitTrials

@[expose] public section

/-!
# The signer's trial reads on a sector-fixed table are a deterministic run

The signer runs a classical program of reads (`runStage (Staged.ask A B) k x`). If every read of
`x` (on every branch, `AllIn T x`) is of a cell of `T`, then from an operator satisfying the
invariant `SecInv T H` (sector-fixed for `H` on `T`, no cell of `T` hardwired):

* every read is deterministic: the branch at an answer other than `Selector.value H` is zero
  (`ask_branch_eq_zero`), and the invariant is kept (`keepsI_ask`);
* hence the run is **exactly** the run `runStageAt (Selector.value H)` that performs the same reads
  but continues with the answers of `H` (`runStage_branch_eq`): only the memory changes along the
  reads, and the continuation is `k (x.eval (Selector.value H))`;
* that run keeps the erased label (`runsE_runStageAt`), so it moves it as the continuation does.

The honest WOTS trials of a valid index are reads of the honest trial addresses
(`allIn_trials`), whose answers at `H` are the selections of `Commit.selection`
(`eval_trials`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

open Matrix IPFunctor Stopped StaticWave GraphSigner Deploy Trial QuantumBridge Security
  Security.GraphView Concrete Qrpm.Core _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker

/-! ## Programs of reads at known answers -/

section prog

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {B : QReg} {α β : Type}

/-- **The run of a classical program of reads at known answers**: every call is read, but the
continuation follows the answer `ans`. -/
noncomputable def runStageAt (ans : Input → HashOutput)
    (port : Input → Stage X Z D M good B HashOutput) (k : α → Stage X Z D M good B β) :
    Calls α → Stage X Z D M good B β
  | .pure a => k a
  | .call x r => (port x).bind fun _ ↦ runStageAt ans port k (r (ans x))

/-- Every call of the program, on every branch, satisfies `p`. -/
def AllCalls (p : Input → Prop) : Calls α → Prop
  | .pure _ => True
  | .call x r => p x ∧ ∀ y, AllCalls p (r y)

theorem allCalls_bind {p : Input → Prop} {x : Calls α} {k : α → Calls β} (hx : AllCalls p x)
    (hk : ∀ a, AllCalls p (k a)) : AllCalls p (x >>= k) := by
  induction x with
  | pure a => exact hk a
  | call q r ih => exact ⟨hx.1, fun y ↦ ih y (hx.2 y)⟩

theorem allCalls_sequenceFin {p : Input → Prop} {n : ℕ} (x : Fin n → Calls α)
    (hx : ∀ i, AllCalls p (x i)) : AllCalls p (sequenceFin x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [sequenceFin]
    exact allCalls_bind (hx 0) fun _ ↦ allCalls_bind (ih _ fun i ↦ hx i.succ) fun _ ↦ trivial

end prog

/-! ## The honest trials -/

section trials

variable [Params] (A : PublicParameter) (d : PublicData)

/-- The trial reads of a valid key below the cutoff are reads of honest trial addresses. -/
theorem allCalls_tryWord {i : Index} (hi : Landed i) (l : Layer) :
    ∀ (n c : ℕ), c + n ≤ leanSphincs.Quantum.Selection.selectionCutoff →
      AllCalls (fun x ↦ address x.val ∈ Commit.trialAddrs A d) (tryWord A d i l n c)
  | 0, _, _ => trivial
  | n + 1, c, hc => by
    refine ⟨Commit.trialInput_mem_trialCells A d address hi l (by omega), fun y ↦ ?_⟩
    beta_reduce
    split
    · trivial
    · exact allCalls_tryWord hi l n (c + 1) (by omega)

/-- **The trials of a landed digest read only honest trial addresses.** -/
theorem allCalls_trials {a : Cell} (ha : Landed (ix a)) :
    AllCalls (fun x ↦ address x.val ∈ Commit.trialAddrs A d)
      (trials A d a leanSphincs.Quantum.Selection.selectionCutoff) :=
  allCalls_sequenceFin _ fun l ↦ allCalls_tryWord A d ha l _ 0 (by omega)


/-- A landed accepted cell has a valid index. -/
theorem landed_ix {tr : List Cell} {a : Cell} (h : accepted digestLands tr = some a) :
    Landed (ix a) := by
  have hh := (accepted_mem_hit digestLands h).2
  unfold ix
  rw [digestIndex_truncate]
  exact of_decide_eq_true hh

end trials

/-! ## The signer's reads on the comparison runtime -/

/-- A bind whose first instrument has a single nonzero branch on `ρ`. -/
theorem branch_bind_single {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R] {γ δ : Type}
    (x : SubInstrument P Q γ) (k : γ → SubInstrument Q R δ) (y₀ : γ) (ρ : Matrix P P ℂ)
    (hz : ∀ y, y ≠ y₀ → x.branch y ρ = 0) (b : δ) :
    (x.bind k).branch b ρ = (k y₀).branch b (x.branch y₀ ρ) := by
  erw [DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single y₀ fun y hy ↦ by rw [hz y hy, map_zero]]

end leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

end
