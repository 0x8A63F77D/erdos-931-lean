module
public import Erdos931.FourThree.First.Core.FourThreeFirstBridgeSliced
public import Erdos931.FourThree.First.Core.FourThreeFirstSemanticConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual first four-against-three interval, with the original normalized
finite-label, common-pole and proportional pole-order hypotheses.
The normalized matrix-row premise has now been discharged by the
one real source witness. -/
theorem firstCase (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles, (pole G a:ℤ)*F.M = (G.M:ℤ)*pole F a)
    (hm : (F.M:ℤ)<G.M) (hd : 5*(G.M:ℤ)<6*(F.M:ℤ)) : False :=
  firstCase_of_normalized firstNormalizedRows_sliced F G hp hj hinf hfin hm hd

#print axioms firstCase

end Conjectures.Erdos.P931.FourThree
