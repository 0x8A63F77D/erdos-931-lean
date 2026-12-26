module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BridgeSliced
public import Erdos931.FourThree.Case5.Core.FourThreeCase5SemanticConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual four-against-three open slope interval (4/3, 3/2), with the original normalized
finite-label, common-pole and proportional pole-order hypotheses.
The normalized matrix-row premise is discharged by the exact frozen source witness. -/
theorem case5Case (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M : ℤ) - G.Q) * F.M = (G.M : ℤ) * ((F.M : ℤ) - F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a : ℤ) * F.M = (G.M : ℤ) * pole F a)
    (hl : 4*(F.M:ℤ)<3*(G.M:ℤ)) (hr : 2*(G.M:ℤ)<3*(F.M:ℤ)) : False :=
  case5Case_of_normalized case5NormalizedRows_sliced F G hp hj hinf hfin hl hr

#print axioms case5BlocksAll
#print axioms case5RowAtOK
#print axioms case5BTableValid
#print axioms case5RowsAll
#print axioms case5RowChecks_of_mem
#print axioms case5RowValue_eq_sum_fin
#print axioms case5Case

end Conjectures.Erdos.P931.FourThree
