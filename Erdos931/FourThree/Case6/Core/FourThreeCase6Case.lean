module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BridgeSliced
public import Erdos931.FourThree.Case6.Core.FourThreeCase6SemanticConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual resonant four-against-three singleton slope 3/2, with the original normalized
finite-label, common-pole and proportional pole-order hypotheses.
The normalized matrix-row premise has now been discharged by the
one real source witness. -/
theorem case6Case (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hd : 2*(G.M:ℤ)=3*(F.M:ℤ)) : False :=
  case6Case_of_normalized case6NormalizedRows_sliced F G hp hj hinf hfin hd

#print axioms case6BlocksAll
#print axioms case6RowAtOK
#print axioms case6BTableValid
#print axioms case6RowsAll
#print axioms case6RowChecks_of_mem
#print axioms case6RowValue_eq_sum_fin
#print axioms case6Case

end Conjectures.Erdos.P931.FourThree
