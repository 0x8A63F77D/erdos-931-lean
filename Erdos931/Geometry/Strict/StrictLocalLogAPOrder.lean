module
public import Erdos931.Geometry.Strict.StrictLocalLogOrder

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def strictReverseAPRootPoly (l : ℕ) : K[X] :=
  ∏ i∈Finset.range l,(1-C (strictAPLabel l i)*X)

omit [CharZero K] in
theorem strictReverseAPRootPoly_ne_zero (l : ℕ) :
    (strictReverseAPRootPoly (K:=K) l)≠0 := by
  intro h
  have h' : (strictReverseAPRootPoly (K:=K) l).coeff 0=1 := by
    simp [strictReverseAPRootPoly,coeff_zero_prod,coeff_mul]
  rw [h,coeff_zero] at h'
  exact zero_ne_one h'

omit [CharZero K] in
theorem strictReverseAPRootPoly_eval (l : ℕ) (z : RatFunc K) (hz : z≠0) :
    aeval z (strictReverseAPRootPoly (K:=K) l)=z^l*aeval z⁻¹ (strictAPRootPoly (K:=K) l) := by
  unfold strictReverseAPRootPoly strictAPRootPoly
  simp only [map_prod,map_sub,map_one,map_mul,aeval_X,aeval_C]
  rw [show z^l=∏ _i∈Finset.range l,z by simp,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp

omit [CharZero K] in
theorem strictReciprocalX_nonconstant :
    ¬∃ c : K,(RatFunc.X:RatFunc K)⁻¹=RatFunc.C c := by
  rintro ⟨d,hd⟩
  have he := congrArg Inv.inv hd
  rw [inv_inv,←map_inv₀] at he
  have h := (transcendental_iff_injective.mp (RatFunc.transcendental_X (K:=K)))
  apply X_sub_C_ne_zero d⁻¹
  apply h
  simp only [map_sub,map_zero,aeval_X,aeval_C]
  change (RatFunc.X:RatFunc K)-RatFunc.C d⁻¹=0
  rw [he,sub_self]

omit [CharZero K] in
/-- The AP log-sum identity in the original coordinate gives the
local reciprocal exponent l−1−j. Applicable to arbitrary signed
integer exponent j satisfying n+1=l−j. -/
theorem strictLocalLog_order_AP (s t : List K) (hlen : s.length=t.length)
    (l : ℕ) (j : ℤ) (n : ℕ) (hn : 0<n) (hjn : (n:ℤ)+1=(l:ℤ)-j)
    (c : K) (hc : c≠0)
    (hSum : ∀ g : RatFunc K, (¬∃ d : K,g=RatFunc.C d) →
      strictLogSum g s-strictLogSum g t=
      algebraMap K (RatFunc K) c*g^j/aeval g (strictAPRootPoly (K:=K) l)) :
    ¬ (X:K[X])^(n+1)∣strictReverseLogPolynomial s-strictReverseLogPolynomial t := by
  let z : RatFunc K := RatFunc.X
  have hz : z≠0 := RatFunc.X_ne_zero
  have h := hSum z⁻¹ strictReciprocalX_nonconstant
  have hL := strictReverseAPRootPoly_eval l z hz
  have hL0 : aeval z (strictReverseAPRootPoly (K:=K) l)≠0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (strictReverseAPRootPoly_ne_zero l)
  apply strictLocalLog_order s t hlen (strictReverseAPRootPoly (K:=K) l)
    (strictReverseAPRootPoly_ne_zero l) c hc n hn
  rw [←RatFunc.aeval_X_left_eq_algebraMap]
  change _=algebraMap K (RatFunc K) c*z^(n+1)/aeval z (strictReverseAPRootPoly (K:=K) l)
  rw [h,hL,inv_zpow]
  have hp : z^(n+1)=z^l*z^(-j) := by
    rw [←zpow_natCast,←zpow_natCast,←zpow_add₀ hz]
    congr 1
  rw [hp]
  have hL' : aeval z⁻¹ (strictAPRootPoly (K:=K) l)≠0 := by
    intro h0
    apply hL0
    rw [hL,h0,mul_zero]
  rw [←zpow_neg]
  field_simp [hz,hL']

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictReverseAPRootPoly_eval
#print axioms Conjectures.Erdos.P931.strictLocalLog_order_AP
