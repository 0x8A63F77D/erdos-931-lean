module
public import Erdos931.Geometry.Strict.StrictTraceNonzero

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K]

/-- Leading coefficient in the base variable rather than the projected variable. -/
def strictBaseLeading (P : K[X][X]) : K[X] := (Bivariate.swap P).leadingCoeff

theorem strictBaseLeading_mul (P Q : K[X][X]) :
    strictBaseLeading (P*Q)=strictBaseLeading P*strictBaseLeading Q := by
  simp [strictBaseLeading,leadingCoeff_mul]

theorem strictBaseLeading_nonzero (P : K[X][X]) (hP : P≠0) :
    strictBaseLeading P≠0 := by
  unfold strictBaseLeading
  exact leadingCoeff_ne_zero.mpr (fun h=>hP (Bivariate.swap.injective (h.trans (map_zero _).symm)))

theorem strictBaseLeading_degree (P : K[X][X]) :
    (strictBaseLeading P).natDegree≤P.natDegree := by
  unfold strictBaseLeading
  rw [←coeff_natDegree]
  apply (strictLateFour_coeffBound_iff _ _).mpr
  · rw [Bivariate.swap_swap_apply]

/-- A factor of a degree-preserving monomial degeneration inherits
the exact projected degree and the same monomial degeneration. -/
theorem strictBaseLeading_factor (P Q : K[X][X]) (hQ : Q≠0)
    (hdiv : P∣Q) (c : K) (hc : c≠0)
    (hspec : strictBaseLeading Q=C c*X^Q.natDegree) :
    ∃ a : K,a≠0 ∧ strictBaseLeading P=C a*X^P.natDegree := by
  obtain ⟨R,rfl⟩ := hdiv
  have hP : P≠0 := fun h=>hQ (by rw [h,zero_mul])
  have hR : R≠0 := fun h=>hQ (by rw [h,mul_zero])
  rw [strictBaseLeading_mul,natDegree_mul hP hR] at hspec
  have hp := strictBaseLeading_nonzero P hP
  have hr := strictBaseLeading_nonzero R hR
  have hd := congrArg Polynomial.natDegree hspec
  rw [natDegree_mul hp hr,natDegree_C_mul hc,natDegree_X_pow] at hd
  have hPd : (strictBaseLeading P).natDegree=P.natDegree := by
    have h1 := strictBaseLeading_degree P
    have h2 := strictBaseLeading_degree R
    omega
  have hD : strictBaseLeading P∣(X:K[X])^(P.natDegree+R.natDegree) := by
    refine ⟨strictBaseLeading R*C c⁻¹,?_⟩
    calc
      _=C c⁻¹*(C c*(X:K[X])^(P.natDegree+R.natDegree)) := by rw [←mul_assoc,←C_mul,inv_mul_cancel₀ hc,C_1,one_mul]
      _=_ := by rw [←hspec]; ring
  obtain ⟨d,_,hassoc⟩ := (dvd_prime_pow prime_X _).mp hD
  obtain ⟨u,hu⟩ := hassoc
  obtain ⟨a,ha,haeq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [←haeq] at hu
  have he := congrArg Polynomial.natDegree hu
  rw [natDegree_mul hp (C_ne_zero.mpr ha.ne_zero),natDegree_C,add_zero,hPd,natDegree_X_pow] at he
  refine ⟨a⁻¹,inv_ne_zero ha.ne_zero,?_⟩
  rw [he]
  calc
    _=C a⁻¹*(strictBaseLeading P*C a) := by rw [mul_comm (strictBaseLeading P),←mul_assoc,←C_mul,inv_mul_cancel₀ ha.ne_zero,C_1,one_mul]
    _=_ := by rw [hu]

/-- Two polynomial relations over the same base variable: if the first
has full-degree degeneration at the reciprocal projected coordinate,
the actual common factor is bounded by the second relation's order there. -/
theorem strictLocalProjection_bound (P Q R : K[X][X]) (hQ : Q≠0) (hR : R≠0)
    (hPQ : P∣Q) (hPR : P∣R) (c : K) (hc : c≠0)
    (hspec : strictBaseLeading Q=C c*X^Q.natDegree) (n : ℕ)
    (horder : ¬ (X:K[X])^(n+1)∣strictBaseLeading R) :
    P.natDegree≤n := by
  obtain ⟨a,ha,hs⟩ := strictBaseLeading_factor P Q hQ hPQ c hc hspec
  by_contra! hn
  obtain ⟨S,rfl⟩ := hPR
  rw [strictBaseLeading_mul,hs] at horder
  apply horder
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) _

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictBaseLeading_factor
#print axioms Conjectures.Erdos.P931.strictLocalProjection_bound
