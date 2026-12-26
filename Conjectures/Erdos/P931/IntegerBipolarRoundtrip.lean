module
public import Conjectures.Erdos.P931.IntegerBipolarTrace

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

theorem integerMean_linearCombination {ι : Type*} (F : RatFunc ℂ) (u : ℂ)
    (s : Finset ι) (c : ι → ℂ) (f : ι → ℂ → ℂ) :
    integerMean F u (fun a=>∑ i∈s,c i*f i a)=
      ∑ i∈s,c i*integerMean F u (f i) := by
  unfold integerMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [mul_left_comm _ (c i)]
  rw [← Finset.mul_sum,mul_div_assoc]

/-- Actual reverse trace of an arbitrary degree-2d polynomial
composed with the early rational map. No special form of that
polynomial, nor reality of its coefficients, is required. -/
theorem integerBipolar_reversePolynomial
    (F G : RatFunc ℂ) (m d : ℕ) (hm : 0<m) (hd : 0<d)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d)
    (P : ℂ[X]) (hP : P.natDegree≤2*d) :
    ∃ R : ℂ[X], R.natDegree≤2 ∧
      R.coeff 2=P.coeff (2*d)*((F.num.leadingCoeff^(2*d)/G.num.leadingCoeff^2+
        (F.num.coeff 0)^(2*d)/(G.num.coeff 0)^2)/2) ∧
      ∀ u,R.eval u=integerMean G u (fun a=>P.eval (normalizedMapAt F a)) := by
  classical
  let n := 2*d+1
  have hall (i : Fin n) := integerBipolar_reversePower F G m d i.val hm hd
    (by have := i.isLt; dsimp [n] at this; omega) hFr hGr hFM hGM hFQ hGQ
  choose Q hQ hc he using hall
  let R := ∑ i : Fin n,C (P.coeff i.val)*Q i
  refine ⟨R,?_,?_ ,?_⟩
  · dsimp only [R]
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (hQ i)
  · dsimp only [R]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
    let top : Fin n := ⟨2*d,by dsimp [n]; omega⟩
    rw [Finset.sum_eq_single top]
    · rw [hc top]
      simp [top]
    · intro i hi hne
      have hval : i.val≠2*d := fun h=>hne (Fin.ext h)
      rw [hc i,ite_eq_right hval,mul_zero]
    · exact fun h=>False.elim (h (Finset.mem_univ top))
  · intro u
    have heval (z : ℂ) : P.eval z=∑ i : Fin n,P.coeff i.val*z^i.val := by
      rw [eval_eq_sum_range' (show P.natDegree<n by dsimp [n]; omega)]
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i*z^i) n).symm
    simp only [R,eval_finsetSum,eval_mul,eval_C,he]
    simp_rw [heval]
    exact (integerMean_linearCombination G u Finset.univ (fun i : Fin n=>P.coeff i.val)
      (fun i a=>(normalizedMapAt F a)^i.val)).symm

/-- The genuine forward-then-reverse square trace has degree at most
two, and its quadratic coefficient is the product of the two true
polar averages, as in the frozen proof's stochastic operator. -/
theorem integerBipolar_roundtrip
    (F G : RatFunc ℂ) (m d : ℕ) (hm : 0<m) (hd : 0<d)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d) :
    ∃ P R : ℂ[X], P.natDegree≤2*d ∧ R.natDegree≤2 ∧
      P.coeff (2*d)=((G.num.leadingCoeff/F.num.leadingCoeff^d)^2+
         (G.num.coeff 0/(F.num.coeff 0)^d)^2)/2 ∧
      R.coeff 2=P.coeff (2*d)*((F.num.leadingCoeff^(2*d)/G.num.leadingCoeff^2+
         (F.num.coeff 0)^(2*d)/(G.num.coeff 0)^2)/2) ∧
      (∀ v,P.eval v=integerMean F v (fun a=>(normalizedMapAt G a)^2)) ∧
      (∀ v,R.eval v=integerMean G v (fun a=>P.eval (normalizedMapAt F a))) := by
  obtain ⟨P,hP,hPc,hPe⟩ := integerBipolar_forwardSquare F G m d hm hd hFr hGr hFM hGM hFQ hGQ
  obtain ⟨R,hR,hRc,hRe⟩ := integerBipolar_reversePolynomial F G m d hm hd hFr hGr hFM hGM hFQ hGQ P hP
  exact ⟨P,R,hP,hR,hPc,hRc,hPe,hRe⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerMean_linearCombination
#print axioms Conjectures.Erdos.P931.integerBipolar_reversePolynomial
#print axioms Conjectures.Erdos.P931.integerBipolar_roundtrip
