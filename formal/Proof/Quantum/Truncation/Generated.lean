module

public import Proof.Rpm.Correctness

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum.Truncation

open Seeded Concrete Rpm

section Keys

variable [Params] [ShakeTable]

/-- In the independent-table experiment, fixing SHAKE and the seed fixes the public
parameter, but not the root. -/
def fixedParameter (seed : MasterSeed) : PublicParameter :=
  keyParameter (@deriveKeys _ Id (idShake ShakeTable.fn) seed)

def generatedKey (seed : MasterSeed) (f : QueryImpl HashSpec Id) : SecretKey :=
  (@keygenFromSeed _ Id _ (idHash f) (idShake ShakeTable.fn) seed).2

theorem generated_parameter (seed : MasterSeed) (f : QueryImpl HashSpec Id) :
    (generatedKey seed f).parameter = fixedParameter seed := rfl

theorem generated_seed (seed : MasterSeed) (f : QueryImpl HashSpec Id) :
    (generatedKey seed f).seed = seed := rfl

end Keys

section Automated

attribute [local instance] automatedUsersKey


end Automated

section Standard

attribute [local instance] standardUsersKey


end Standard

end leanSphincs.Quantum.Truncation

end
