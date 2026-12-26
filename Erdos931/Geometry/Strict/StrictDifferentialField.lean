module
public import Erdos931.Geometry.Strict.StrictRationalDerivation

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K A : Type*} [Field K] [Field A] [Algebra K A]

/-- Restriction of a derivation to an actual stable intermediate field. -/
def strictRestrictDerivation (δ : Derivation K A A) (E : IntermediateField K A)
    (hc : ∀ x∈E,δ x∈E) : Derivation K E E where
  toFun x := ⟨δ x.val,hc x.val x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add δ x.val y.val
  map_smul' c x := by
    apply Subtype.ext
    exact δ.map_smul c x.val
  map_one_eq_zero' := by
    apply Subtype.ext
    exact δ.map_one_eq_zero
  leibniz' x y := by
    apply Subtype.ext
    exact δ.leibniz x.val y.val

/-- Polynomial obtained by applying a field derivation to every
coefficient. -/
def strictDerivCoeffs (δ : Derivation K A A) : Derivation K A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs

theorem strictDerivCoeffs_coeff (δ : Derivation K A A) (P : A[X]) (i : ℕ) :
    (strictDerivCoeffs δ P).coeff i=δ (P.coeff i) := rfl

theorem strictDerivCoeffs_aeval (δ : Derivation K A A) (E : IntermediateField K A)
    (hc : ∀ x∈E,δ x∈E) (x : A) (P : E[X]) :
    δ (aeval x P)=aeval x (strictDerivCoeffs (strictRestrictDerivation δ E hc) P)+
      aeval x P.derivative*δ x := by
  convert Derivation.apply_aeval_eq' (strictRestrictDerivation δ E hc) δ
    (Algebra.linearMap E A) (fun _=>rfl) x P using 1
  simp [strictDerivCoeffs,smul_eq_mul]

/-- An algebraic element whose derivative is in a stable intermediate
field itself lies in that field, provided constants belong to it.
The proof differentiates the monic minimal polynomial and reads the
coefficient just below the leading one. -/
theorem strictDifferential_integral_mem [CharZero A] (δ : Derivation K A A)
    (E : IntermediateField K A) (hc : ∀ x∈E,δ x∈E)
    (hconst : ∀ x,δ x=0→x∈E) (x : A) (hx : IsIntegral E x) (hd : δ x∈E) :
    x∈E := by
  let P := minpoly E x
  let D := strictRestrictDerivation δ E hc
  let y : E := ⟨δ x,hd⟩
  let Q := strictDerivCoeffs D P+C y*P.derivative
  have hp : P.Monic := minpoly.monic hx
  have hn : 0<P.natDegree := minpoly.natDegree_pos hx
  have hQ : aeval x Q=0 := by
    have he := strictDerivCoeffs_aeval δ E hc x P
    rw [show aeval x P=0 from minpoly.aeval E x,map_zero] at he
    change aeval x (strictDerivCoeffs D P+C y*P.derivative)=0
    rw [map_add,map_mul,aeval_C]
    change aeval x (strictDerivCoeffs D P)+δ x*aeval x P.derivative=0
    rw [mul_comm (δ x)]
    exact he.symm
  have hdegree : Q.natDegree<P.natDegree := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [max_lt_iff]
    constructor
    · have hh : (strictDerivCoeffs D P).natDegree≤P.natDegree-1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [strictDerivCoeffs_coeff]
        by_cases hj' : j=P.natDegree
        · rw [hj',hp.coeff_natDegree,Derivation.map_one_eq_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
      omega
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_C,zero_add]; exact natDegree_derivative_lt (by omega))
  have hz : Q=0 := by
    by_contra hne
    exact (not_le_of_gt hdegree) (natDegree_le_of_dvd (minpoly.dvd E x hQ) hne)
  have hcoeff := congrArg (fun R : E[X]=>R.coeff (P.natDegree-1)) hz
  change (strictDerivCoeffs D P+C y*P.derivative).coeff (P.natDegree-1)=0 at hcoeff
  rw [coeff_add,strictDerivCoeffs_coeff,coeff_C_mul,coeff_derivative,
    show P.natDegree-1+1=P.natDegree by omega,hp.coeff_natDegree,one_mul] at hcoeff
  rw [Nat.cast_sub (by omega : 1≤P.natDegree),Nat.cast_one,sub_add_cancel] at hcoeff
  let c : E := (P.coeff (P.natDegree-1))/(P.natDegree:E)
  have hnE : (P.natDegree:E)≠0 := by exact_mod_cast (ne_of_gt hn)
  have hδc : D c= D (P.coeff (P.natDegree-1))/(P.natDegree:E) := by
    unfold c
    rw [D.leibniz_div]
    simp [D.map_natCast]
    field_simp
  have hδcx : δ (c.val+x)=0 := by
    rw [map_add]
    change (D c).val+δ x=0
    rw [hδc]
    have he : (D (P.coeff (P.natDegree-1)))/(P.natDegree:E)=-y := by
      apply (div_eq_iff hnE).mpr
      linear_combination hcoeff
    rw [he]
    change -δ x+δ x=0
    simp
  have hcx := hconst _ hδcx
  have hr := E.sub_mem hcx c.property
  convert hr using 1
  ring

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRestrictDerivation
#print axioms Conjectures.Erdos.P931.strictDerivCoeffs_coeff
#print axioms Conjectures.Erdos.P931.strictDerivCoeffs_aeval
#print axioms Conjectures.Erdos.P931.strictDifferential_integral_mem
