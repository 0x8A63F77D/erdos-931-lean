module
public import Erdos931.Geometry.Strict.StrictOddLogProducts
public import Erdos931.Geometry.Strict.StrictLocalLogAPOrder

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The exact reverse-log vanishing order for lengths 5,7,9 follows
from the binomial residue differential identity, without expanding
large coefficients or adding any matrix/certificate input. -/
theorem strictOddLog_order (j : Fin 3) :
    ¬(X:K[X])^strictOddLogLength j∣
      strictReverseLogPolynomial (strictOddLogPos j)-strictReverseLogPolynomial (strictOddLogNeg j) := by
  have hn : 0<strictOddLogLength j-1 := by fin_cases j <;> decide
  have hEq : strictOddLogLength j-1+1=strictOddLogLength j := by fin_cases j <;> decide
  have hj : ((strictOddLogLength j-1:ℕ):ℤ)+1=(strictOddLogLength j:ℤ)-0 := by omega
  have hc : strictOddLogScale (K:=K) j≠0 := by fin_cases j <;> norm_num [strictOddLogScale]
  have h := strictLocalLog_order_AP (strictOddLogPos (K:=K) j) (strictOddLogNeg (K:=K) j)
    (strictOddLog_length j) (strictOddLogLength j) 0 (strictOddLogLength j-1) hn hj
    (strictOddLogScale j) hc (by
      intro g hg
      simpa only [zpow_zero,mul_one] using strictOddLogSum_identity j g hg)
  rwa [hEq] at h

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddLog_order
