module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BridgeSliced
public import Erdos931.FourThree.Case4.Core.FourThreeCase4SemanticConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual four-against-three singleton slope 4/3, with the original normalized
finite-label, common-pole and proportional pole-order hypotheses.
The normalized matrix-row premise is discharged by the exact frozen source witness. -/
theorem case4Case (F G : InfinityPoleMap K) (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M : ℤ) - G.Q) * F.M = (G.M : ℤ) * ((F.M : ℤ) - F.Q))
    (hfin : ∀ a ∈ F.poles, (pole G a : ℤ) * F.M = (G.M : ℤ) * pole F a)
    (hd : 3*(G.M:ℤ)=4*(F.M:ℤ)) : False :=
  case4Case_of_normalized case4NormalizedRows_sliced F G hp hj hinf hfin hd

#print axioms case4BlocksAll
#print axioms case4RowAtOK
#print axioms case4BTableValid
#print axioms case4RowsAll
#print axioms case4RowChecks_of_mem
#print axioms case4RowValue_eq_sum_fin
#print axioms case4Case

end Conjectures.Erdos.P931.FourThree
