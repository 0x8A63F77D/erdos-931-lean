module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BridgeSliced
public import Erdos931.FourThree.Case7.Core.FourThreeCase7SemanticConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual four-against-three open slope interval (3/2, 2), with the original normalized
finite-label, common-pole and proportional pole-order hypotheses.
The normalized matrix-row premise is discharged by the exact frozen source witness. -/
theorem case7Case (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M : ℤ) - G.Q) * F.M = (G.M : ℤ) * ((F.M : ℤ) - F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a : ℤ) * F.M = (G.M : ℤ) * pole F a)
    (hl : 3*(F.M:ℤ)<2*(G.M:ℤ)) (hr : (G.M:ℤ)<2*(F.M:ℤ)) : False :=
  case7Case_of_normalized case7NormalizedRows_sliced F G hp hj hinf hfin hl hr

#print axioms case7BlocksAll
#print axioms case7RowAtOK
#print axioms case7BTableValid
#print axioms case7RowsAll
#print axioms case7RowChecks_of_mem
#print axioms case7RowValue_eq_sum_fin
#print axioms case7Case

end Conjectures.Erdos.P931.FourThree
