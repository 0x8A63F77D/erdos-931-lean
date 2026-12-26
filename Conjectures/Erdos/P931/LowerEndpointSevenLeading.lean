module
public import Conjectures.Erdos.P931.LaurentTraceLeading
public import Conjectures.Erdos.P931.UpperEndpointGeometry

/-! Exact pole constants from the *same* cleared endpoint identity
used in the shared-mark residue formulas. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace UpperEndpoint
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem endpointMarkProduct_constant (p : K[X]) (d : ℕ) (hd : 0<d) (S : Finset K) :
    (endpointMarkProduct p d S).coeff 0 = p.coeff 0^S.card := by
  classical
  rw [endpointMarkProduct,coeff_zero_prod]
  simp only [fibrePolynomial_constant p d hd,Finset.prod_const]

theorem sevenPoleConstant_infty (p q : K[X]) (d e : ℕ)
    (hp : d<p.natDegree) (hq : e<q.natDegree)
    (S T : Finset K) (hS : S.card=7) (hT : T.card=3) (c : K)
    (hID : endpointMarkProduct p d S=
      C c*(endpointMarkProduct q e T*endpointEuler p d)) :
    c*((p.natDegree-d:ℕ):K)*(q.leadingCoeff/p.leadingCoeff^2)^3=1 := by
  have hp0 : p≠0 := by intro h; rw [h,natDegree_zero] at hp; omega
  have hl := congrArg (fun P : K[X]=>P.leadingCoeff) hID
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,
    endpointMarkProduct_leading p d hp S,endpointMarkProduct_leading q e hq T,
    endpointEuler_leading p d hp,hS,hT,← Nat.cast_sub hp.le] at hl
  have hpc := leadingCoeff_ne_zero.mpr hp0
  have heq : p.leadingCoeff^6 = c*((p.natDegree-d:ℕ):K)*q.leadingCoeff^3 := by
    apply mul_right_cancel₀ hpc
    linear_combination hl
  field_simp [hpc]
  linear_combination -heq

omit [CharZero K] in
theorem sevenPoleConstant_zero (p q : K[X]) (d e : ℕ)
    (hd : 0<d) (he : 0<e) (hp0 : p.coeff 0≠0)
    (S T : Finset K) (hS : S.card=7) (hT : T.card=3) (c : K)
    (hID : endpointMarkProduct p d S=
      C c*(endpointMarkProduct q e T*endpointEuler p d)) :
    c*(d:K)*(q.coeff 0/(p.coeff 0)^2)^3= -1 := by
  have hl := congrArg (fun P : K[X]=>P.coeff 0) hID
  have hc0 : (endpointMarkProduct q e T*endpointEuler p d).coeff 0 =
      (endpointMarkProduct q e T).coeff 0*(endpointEuler p d).coeff 0 := by
    simp only [coeff_zero_eq_eval_zero,eval_mul]
  rw [coeff_C_mul,hc0,endpointMarkProduct_constant p d hd S,
    endpointMarkProduct_constant q e he T,endpointEuler_coeff,hS,hT,Nat.cast_zero,zero_sub] at hl
  have heq : (p.coeff 0)^6 = -(c*(d:K)*(q.coeff 0)^3) := by
    apply mul_right_cancel₀ hp0
    linear_combination hl
  field_simp [hp0]
  linear_combination heq

/-- Pole constants for the actual reduced maps at 7+3, not a
new assumption on the leading coefficients. -/
theorem actualSevenPoleConstants [IsAlgClosed K] [DecidableEq K]
    (F G : RatFunc K) (S T : Finset K) (c : K)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdeg : G.num.natDegree=2*F.num.natDegree) (hS : S.card=7) (hT : T.card=3)
    (hID : endpointRFProduct F S=(algebraMap K[X] (RatFunc K)) (C c)*
      endpointRFProduct G T*endpointRFEuler F) :
    c*((F.num.natDegree-F.denom.natDegree:ℕ):K)*
      (G.num.leadingCoeff/F.num.leadingCoeff^2)^3=1 ∧
    (0<F.denom.natDegree → c*(F.denom.natDegree:K)*
      (G.num.coeff 0/(F.num.coeff 0)^2)^3= -1) := by
  have hend : S.card*F.num.natDegree=T.card*G.num.natDegree+F.num.natDegree := by
    rw [hS,hT,hdeg]
    omega
  have hnum := endpointNumerator_of_ratFunc_identity F G S T c hFroots hGroots hmode hend hID
  refine ⟨sevenPoleConstant_infty F.num G.num _ _ hF hG S T hS hT c hnum,?_⟩
  intro hd
  have he : 0<G.denom.natDegree := by
    rcases hmode with ⟨hf,hg⟩|⟨hf,hg⟩ <;> omega
  exact sevenPoleConstant_zero F.num G.num _ _ hd he
    (ratFunc_num_constant_ne_zero F hFroots hd) S T hS hT c hnum

/-- Over the real coefficient subfield of C the cubics determine the
opposite sign of the second actual pole ratio. -/
theorem sevenPoleRatio_opposite (a b c : ℂ) (m : ℕ)
    (ha : a.im=0) (hb : b.im=0)
    (hA : c*(m:ℂ)*a^3=1) (hB : c*(m:ℂ)*b^3= -1) :
    b= -a := by
  have hc : c*(m:ℂ) ≠ 0 := by intro h; rw [h,zero_mul] at hA; exact zero_ne_one hA
  have hcube : b^3=(-a)^3 := by
    apply mul_left_cancel₀ hc
    rw [hB,show (-a)^3= -(a^3) by ring,mul_neg,hA]
  have ha' : a=(a.re:ℂ) := by apply Complex.ext <;> simp [ha]
  have hb' : b=(b.re:ℂ) := by apply Complex.ext <;> simp [hb]
  have hr : b.re^3=(-a.re)^3 := by
    have hh := hcube
    rw [ha',hb',← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_pow] at hh
    exact Complex.ofReal_injective hh
  have heq : b.re= -a.re := by
    have hf : (b.re+a.re)*(b.re^2-b.re*a.re+a.re^2)=0 := by nlinarith [hr]
    rcases mul_eq_zero.mp hf with h|h
    · linarith
    · have hh : b.re^2+a.re^2=0 := by
        nlinarith [sq_nonneg (b.re-a.re)]
      nlinarith [sq_nonneg b.re,sq_nonneg a.re,sq_nonneg (b.re+a.re)]
  rw [ha',hb',heq,Complex.ofReal_neg]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenPoleConstant_infty
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenPoleConstant_zero

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualSevenPoleConstants
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenPoleRatio_opposite
