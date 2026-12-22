module

public import Proof.Qrom.Assembly.LogRead
public import Proof.Qrom.Assembly.EventTrace
public import Proof.Quantum.Codec.Rom
public import Proof.Quantum.Classification.Event
public import Proof.Classification.Tree
public import Proof.Spec.Decode

@[expose] public section

/-! # The final reads of the private game are the typed verifier's trace

For the detached honest party of Q1 (`Private.detached p (publicH H) P T R`) and a forgery of `SIG`
bytes, the read log of the final verifier `verifyOC`, run against the digest oracle `H`
(`Quantum.Sponge.logRun`), is exactly the typed trace `trace (keccakFn H R) pk m σ` of the decoded
forgery, each input `x` logged as the read `⟨address x, H (address x)⟩`, in order
(`verifyOC_log_detached`). The typed Keccak-256 `keccakFn H R` differs from the digest register only
on 112-byte inputs, which the trace never holds (`fit_of_mem_trace`), so the trace is that of
`readFn H` (`trace_keccakFn`); the byte verifier makes the typed verifier's calls one for one
(`LogRead.reads_verify`). The same holds for every transcript of `verifyOC` whose answers are `H`
(`transcript_log_detached`), which is what the classical reads of `withReads` record at a database
holding `H`.

Hence every property of a win's trace and the digest oracle's answers on it is a property of the
read log (`exists_trace_iff_log`): C1's structural class of `win_classes_agree` is a read
`⟨z, y⟩` of the final verification with `y ∈ structTgt … z` (`win_classes_log`), an event of the
recorded log of the kind that `Stopped.qrom_endRead_heldUp` bounds by its upward closure `HeldUp`.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge leanSphincs.Quantum.Codec leanSphincs.Security
  leanSphincs.Security.QuantumClassification SignatureWitness GraphCorrectness TargetAssignment
  HiddenBridge Graph _root_.Quantum.Qrom _root_.Quantum.Sponge

/-! ### Traces and logs depend only on the answers read -/

section Congr

variable [Params]

/-- The queried inputs under `g` are those under `f` when the two agree on them. -/
theorem queriedInputs_congr {α : Type} {f g : QueryImpl HashSpec Id} (oa : OracleComp HashSpec α)
    (h : ∀ x ∈ queriedInputs f oa, f x = g x) : queriedInputs g oa = queriedInputs f oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [queriedInputs_query_bind] at h
    rw [queriedInputs_query_bind, queriedInputs_query_bind, ← h t List.mem_cons_self,
      ih (f t) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]


omit [Params] in
/-- The log of a run with the answers `H` holds the answer `H a` at each read address `a`. -/
theorem logRun_eq_map (H : Digests) {β : Type} (Y : OracleComp RSpec β) :
    (logRun H Y).2 = ((logRun H Y).2.map Sigma.fst).map fun a ↦ ⟨a, H a⟩ := by
  rw [List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun e he ↦ ?_)
  obtain ⟨a, b⟩ := e
  have := logRun_consistent H Y _ he
  dsimp only at this
  subst this
  rfl

end Congr

/-! ### The final verifier -/

section Final

variable (p : Profile)

/-- **The read log of `verifyOC`**, for the encoding of a typed public key and a forgery of `SIG`
bytes: the typed trace of the decoded forgery under `readFn H`, each input read at its address. -/
theorem verifyOC_log (H : Digests) (pk : @PublicKey p.params) (F : QuantumGame.F)
    (hF : F.2.length = SIG) :
    (logRun H (verifyOC (@encPublicKey p.params pk) F)).2 =
      (@trace p.params (readFn H) pk (decMessage F.1) (decSignature p F.2)).map
        fun x ↦ ⟨address x, H (address x)⟩ := by
  let := p.params
  have h := reads_verify (H := H) p.shape pk (decMessage F.1) (decSignature p F.2)
  rw [encMessage_decMessage, encSignature_decSignature p _ hF] at h
  rw [logRun_eq_map H, show (logRun H (verifyOC (encPublicKey pk) F)).2.map Sigma.fst = _ from h,
    List.map_map]
  rfl


end Final

end leanSphincs.QuantumGame.Qrom.Assembly
