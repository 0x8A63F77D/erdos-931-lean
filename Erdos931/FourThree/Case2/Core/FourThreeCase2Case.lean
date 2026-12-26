module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2BridgeSliced
public import Erdos931.FourThree.Case2.Core.FourThreeCase2SemanticConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual singleton four-against-three slope 6/5, with the original normalized
finite-label, common-pole and proportional pole-order hypotheses.
The normalized matrix-row premise has now been discharged by the
one real source witness. -/
theorem case2Case (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hd : 5*(G.M:ℤ)=6*(F.M:ℤ)) : False :=
  case2Case_of_normalized case2NormalizedRows_sliced F G hp hj hinf hfin hd

#print axioms case2BlocksAll
#print axioms case2RowAtOK
#print axioms case2BTableValid
#print axioms case2RowsAll
#print axioms case2RowChecks_of_mem
#print axioms case2RowValue_eq_sum_fin
#print axioms case2Case

end Conjectures.Erdos.P931.FourThree
