module
public import Erdos931.Geometry.Strict.StrictDifferentialAlgebraic

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero A]

/-- Multiplicative counterpart of the additive minimal-polynomial descent.
If δx/x belongs to a stable intermediate field, the monic minimal
polynomial has each coefficient obey the appropriate differential equation. -/
theorem strictMultiplicative_minpoly_coeff (δ : Derivation K A A)
    (E : IntermediateField K A) (hc : ∀ x∈E,δ x∈E)
    (x : A) (hx : IsIntegral E x)
    (a : E) (hd : δ x=(a:A)*x) (i : ℕ) :
    let P := minpoly E x
    let D := strictRestrictDerivation δ E hc
    D (P.coeff i)=((P.natDegree:E)-(i:E))*a*P.coeff i := by
  let P := minpoly E x
  let D := strictRestrictDerivation δ E hc
  let Q := strictDerivCoeffs D P+C a*X*P.derivative-C ((P.natDegree:E)*a)*P
  have hp : P.Monic := minpoly.monic hx
  have hn : 0<P.natDegree := minpoly.natDegree_pos hx
  have hQ : aeval x Q=0 := by
    have he := strictDerivCoeffs_aeval δ E hc x P
    rw [show aeval x P=0 from minpoly.aeval E x,map_zero,hd] at he
    change aeval x (strictDerivCoeffs D P+C a*X*P.derivative-C ((P.natDegree:E)*a)*P)=0
    rw [map_sub,map_add,map_mul,map_mul,map_mul,aeval_C,aeval_X,show aeval x P=0 from minpoly.aeval E x,mul_zero,sub_zero]
    change aeval x (strictDerivCoeffs D P)+(a:A)*x*aeval x P.derivative=0
    linear_combination -he
  have hcoef (j : ℕ) : Q.coeff j =
      D (P.coeff j)+(j:E)*a*P.coeff j-(P.natDegree:E)*a*P.coeff j := by
    unfold Q
    rw [coeff_sub,coeff_add,strictDerivCoeffs_coeff,coeff_C_mul]
    rw [mul_assoc,coeff_C_mul]
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
      ring
  have hdegree : Q.natDegree<P.natDegree := by
    have hh : Q.natDegree≤P.natDegree-1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hcoef]
      by_cases hj' : j=P.natDegree
      · rw [hj',hp.coeff_natDegree,Derivation.map_one_eq_zero]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
        ring
    omega
  have hz : Q=0 := by
    by_contra hne
    exact (not_le_of_gt hdegree) (natDegree_le_of_dvd (minpoly.dvd E x hQ) hne)
  have h := hcoef i
  rw [hz,coeff_zero] at h
  change D (P.coeff i)=((P.natDegree:E)-(i:E))*a*P.coeff i
  linear_combination -h

/-- Once the coefficient immediately below the leading term is nonzero,
multiplicative differential descent is as short as additive descent. -/
theorem strictMultiplicative_integral_mem (δ : Derivation K A A)
    (E : IntermediateField K A) (hc : ∀ x∈E,δ x∈E)
    (hconst : ∀ x,δ x=0→x∈E) (x : A) (hx : IsIntegral E x)
    (a : E) (hd : δ x=(a:A)*x)
    (htrace : (minpoly E x).coeff ((minpoly E x).natDegree-1)≠0) : x∈E := by
  let P := minpoly E x
  let D := strictRestrictDerivation δ E hc
  let c : E := P.coeff (P.natDegree-1)
  have hn : 0<P.natDegree := minpoly.natDegree_pos hx
  have hD := strictMultiplicative_minpoly_coeff δ E hc x hx a hd (P.natDegree-1)
  change D c=(((P.natDegree:E)-((P.natDegree-1:ℕ):E))*a)*c at hD
  rw [Nat.cast_sub (by omega : 1≤P.natDegree),Nat.cast_one,sub_sub_cancel,one_mul] at hD
  have hc0 : (c:A)≠0 := by exact_mod_cast htrace
  have hder : δ (c:A)=(a:A)*(c:A) := congrArg Subtype.val hD
  have hd0 : δ (x/(c:A))=0 := by
    rw [δ.leibniz_div,hd,hder]
    simp only [smul_eq_mul]
    ring
  have hm := E.mul_mem (hconst _ hd0) c.property
  rwa [div_mul_cancel₀ _ hc0] at hm

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictMultiplicative_minpoly_coeff
#print axioms Conjectures.Erdos.P931.strictMultiplicative_integral_mem
