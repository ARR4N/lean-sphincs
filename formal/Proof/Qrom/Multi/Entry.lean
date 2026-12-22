module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Runtime

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum

noncomputable def seqUnit {s : QuantumOracleSpec.{0, 0}} {B : QReg} :
    (n : ℕ) → (Fin n → QComp s B B Unit) → QComp s B B Unit
  | 0, _ => QuantumComp₂.pure ()
  | n+1, f => (f 0).bind fun _ ↦ seqUnit n fun i ↦ f i.succ

end leanSphincs.QuantumGame.Multi.Shared
