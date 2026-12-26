module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3BridgeSliced
public import Erdos931.FourThree.Case3.Core.FourThreeCase3SemanticConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual four-against-three interval (6/5,4/3), with the original normalized
finite-label, common-pole and proportional pole-order hypotheses.
The normalized matrix-row premise has now been discharged by the
one real source witness. -/
theorem case3Case (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hl : 6*(F.M:ℤ)<5*(G.M:ℤ)) (hr : 3*(G.M:ℤ)<4*(F.M:ℤ)) : False :=
  case3Case_of_normalized case3NormalizedRows_sliced F G hp hj hinf hfin hl hr

#print axioms case3BlocksAll
#print axioms case3RowAtOK
#print axioms case3BTableValid
#print axioms case3RowsAll
#print axioms case3RowChecks_of_mem
#print axioms case3RowValue_eq_sum_fin
#print axioms case3Case

end Conjectures.Erdos.P931.FourThree
