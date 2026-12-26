module
public import Conjectures.Erdos.P931.UpperEndpointTrace
public import Conjectures.Erdos.P931.LowerEndpointSharedTrace
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Actual upper-endpoint marker geometry and positive real trace

Use the verified endpoint numerator argument with the two coordinates
exchanged. The same constant c gives the genuine binomial-square
residues, the simplicity and sharing of all early marked roots, and
the positive quadratic trace. Reality of c is derived from the
leading coefficients of the actual normalized rational maps, not
from a stand-in real table. The scalar point inequality used in U2
is proved without square roots or an assumed Jensen inequality.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem endpointMarkProduct_leading {K : Type*} [Field K]
    (p : K[X]) (d : ℕ) (hp : d<p.natDegree) (S : Finset K) :
    (endpointMarkProduct p d S).leadingCoeff=p.leadingCoeff^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [endpointMarkProduct]
  | insert i S hi ih =>
    unfold endpointMarkProduct
    rw [Finset.prod_insert hi,leadingCoeff_mul,fibrePolynomial_leading p d hp,
      Finset.card_insert_of_notMem hi,pow_succ']
    change p.leadingCoeff*(endpointMarkProduct p d S).leadingCoeff=_
    rw [ih]

theorem endpointEuler_leading {K : Type*} [Field K] [CharZero K]
    (p : K[X]) (d : ℕ) (hp : d<p.natDegree) :
    (endpointEuler p d).leadingCoeff=((p.natDegree:K)-(d:K))*p.leadingCoeff := by
  change (endpointEuler p d).coeff (endpointEuler p d).natDegree=_
  rw [endpointEuler_degree p d hp,endpointEuler_coeff,← coeff_natDegree]

/-- Reality of the actual upper endpoint constant, already after
clearing the denominator. Only reality of the actual leading
coefficients is needed; the normalized maps may have nonreal roots. -/
theorem upperNumeratorConstant_real
    (p q : ℂ[X]) (d e : ℕ) (hp : d<p.natDegree) (hq : e<q.natDegree)
    (S T : Finset ℂ) (c : ℂ)
    (hpreal : p.leadingCoeff.im=0) (hqreal : q.leadingCoeff.im=0)
    (hID : endpointMarkProduct p d S=
      C c*(endpointMarkProduct q e T*endpointEuler p d)) :
    c.im=0 := by
  have hl := congrArg (fun P : ℂ[X] => P.leadingCoeff) hID
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,
    endpointMarkProduct_leading p d hp S,endpointMarkProduct_leading q e hq T,
    endpointEuler_leading p d hp] at hl
  have hpc : p.leadingCoeff=(p.leadingCoeff.re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hpreal
  have hqc : q.leadingCoeff=(q.leadingCoeff.re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hqreal
  let a := p.leadingCoeff.re
  let b := q.leadingCoeff.re
  let A : ℝ := b^T.card*(((p.natDegree:ℝ)-(d:ℝ))*a)
  let B : ℝ := a^S.card
  have hAB : (B:ℂ)=c*(A:ℂ) := by
    simp only [A,B,a,b,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_natCast,← hpc,← hqc]
    exact hl
  have hp0 : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hp
    omega
  have hq0 : q≠0 := by
    intro h
    rw [h,natDegree_zero] at hq
    omega
  have ha : a≠0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hp0
    rw [hpc,show p.leadingCoeff.re=0 from h,Complex.ofReal_zero]
  have hb : b≠0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hq0
    rw [hqc,show q.leadingCoeff.re=0 from h,Complex.ofReal_zero]
  have hdiff : ((p.natDegree:ℝ)-(d:ℝ))≠0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hA : A≠0 := mul_ne_zero (pow_ne_zero _ hb) (mul_ne_zero hdiff ha)
  have hi := congrArg Complex.im hAB
  simp only [Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,mul_zero,zero_add] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right hA

/-- Take the real part of the actual trace at a real fibre. Its
quadratic coefficient is positive for a nonzero real scalar even
though the roots themselves may be nonreal. -/
theorem actualEulerSquareTraceReal
    (F : RatFunc ℂ) (c : ℝ) (hc : c≠0)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hmode : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree) :
    ∃ A B C₀ : ℝ, 0<A ∧ ∀ v : ℝ,
      (∑ a∈(F.num-C (v:ℂ)*F.denom).roots.toFinset,
        (rootMultiplicity a (F.num-C (v:ℂ)*F.denom):ℂ)*
          ((c:ℂ)*endpointEulerAt F a)^2).re = A*v^2+B*v+C₀ := by
  obtain ⟨T,hT,hEval⟩ := actualEulerSquareTrace F (c:ℂ) hroots hF hmode
  let A : ℝ := (F.num.natDegree:ℝ)*(c*((F.num.natDegree-F.denom.natDegree:ℕ):ℝ))^2
  have hM : 0<(F.num.natDegree:ℝ) := by exact_mod_cast (by omega : 0<F.num.natDegree)
  have hm : ((F.num.natDegree-F.denom.natDegree:ℕ):ℝ)≠0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hA : 0<A := mul_pos hM (sq_pos_of_ne_zero (mul_ne_zero hc hm))
  refine ⟨A,(T.coeff 1).re,(T.coeff 0).re,hA,?_⟩
  intro v
  have hp := Polynomial.eq_X_add_C_of_natDegree_le_one hT
  have hTreal : (T.eval (v:ℂ)).re=(T.coeff 1).re*v+(T.coeff 0).re := by
    conv_lhs => rw [hp]
    simp only [eval_add,eval_mul,eval_C,eval_X,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hh := congrArg Complex.re (hEval (v:ℂ))
  have hhead :
      (F.num.natDegree:ℂ)*((c:ℂ)*((F.num.natDegree-F.denom.natDegree:ℕ):ℂ))^2*(v:ℂ)^2 =
        ((A*v^2:ℝ):ℂ) := by
    simp only [A,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [hhead,Complex.add_re,Complex.ofReal_re,hTreal] at hh
  simpa only [add_assoc] using hh

/-- Tangent bound sufficient for the weighted U2 inequality, valid
without introducing real square roots. -/
theorem reciprocal_tangent (x : ℝ) (hx : 0<x) :
    (3-x^2)/2 ≤ 1/x := by
  apply (le_div_iff₀ hx).2
  have h := mul_nonneg (sq_nonneg (x-1)) (by linarith : 0≤x+2)
  nlinarith only [h]


/-- Binomial-weight form of the tangent bound; this is applied to
a true marked root via the square residue identity below. -/
theorem upperPoint_bound (A B e w : ℝ)
    (hA : 0<A) (hB : 0<B) (he : 0<e)
    (hw : w=A^2/(e^2*B^2)) :
    A*(3-w)/2 ≤ e*B := by
  have hden : 0<e*B := mul_pos he hB
  have hx : 0<A/(e*B) := div_pos hA hden
  have hsq : (A/(e*B))^2=w := by rw [div_pow,mul_pow,hw]
  have hh := mul_le_mul_of_nonneg_left (reciprocal_tangent _ hx) hA.le
  rw [hsq] at hh
  have hr : A*(1/(A/(e*B)))=e*B := by
    field_simp [hA.ne',hden.ne']
  rw [hr] at hh
  simpa only [mul_div_assoc] using hh

/-- Same endpoint constant for actual early roots and their positive
quadratic trace. This is the upper endpoint with the original two
coordinates exchanged in the verified marker geometry theorem.
No early simplicity or sharing hypothesis is added. -/
theorem actualUpperTraceGeometry
    (F G : RatFunc ℂ) (n r : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (r+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots)
    (hend : (r+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    ∃ c : ℂ, c≠0 ∧ c.im=0 ∧
      (∀ i j : ℕ, i≤n → j≤r → ∀ a,
        a∈(F.num-C (i:ℂ)*F.denom).roots →
        a∈(G.num-C (j:ℂ)*G.denom).roots →
        ((endpointNormalizedW r (n+1) c F a)^2).re =
          (Nat.choose n i:ℝ)^2/
            ((rootMultiplicity a (G.num-C (j:ℂ)*G.denom):ℝ)^2*(Nat.choose r j:ℝ)^2) ∧
        (Nat.choose n i:ℝ)*(3-((endpointNormalizedW r (n+1) c F a)^2).re)/2 ≤
          (rootMultiplicity a (G.num-C (j:ℂ)*G.denom):ℝ)*(Nat.choose r j:ℝ)) ∧
      (∀ i : ℕ, i≤n → ∀ a, a∈(F.num-C (i:ℂ)*F.denom).roots →
        a≠0 ∧ rootMultiplicity a (F.num-C (i:ℂ)*F.denom)=1 ∧
          ∃ j : ℕ, j≤r ∧ a∈(G.num-C (j:ℂ)*G.denom).roots) ∧
      ∃ A B C₀ : ℝ, 0<A ∧ ∀ v : ℝ,
        (∑ a∈(F.num-C (v:ℂ)*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C (v:ℂ)*F.denom):ℂ)*
          (endpointNormalizedW r (n+1) c F a)^2).re = A*v^2+B*v+C₀ := by
  have hmode' : (G.denom.natDegree=0 ∧ F.denom.natDegree=0) ∨
      (G.num.natDegree=2*G.denom.natDegree ∧ F.num.natDegree=2*F.denom.natDegree) :=
    hmode.elim (fun h => Or.inl ⟨h.2,h.1⟩) (fun h => Or.inr ⟨h.2,h.1⟩)
  obtain ⟨c,hc,hID,hW,hEarly,_⟩ := actualEndpointMarkerGeometry G F r (n+1)
    (by omega) hGroots hFroots hG hF hmode' hshare hend
  have hnum := endpointNumerator_of_ratFunc_identity G F
    (consecutiveLabels (K:=ℂ) (r+1)) (consecutiveLabels (K:=ℂ) (n+1)) c
    hGroots hFroots hmode' (by simpa only [consecutiveLabels_card] using hend) hID
  have hcReal := upperNumeratorConstant_real G.num F.num G.denom.natDegree F.denom.natDegree
    hG hF _ _ c hGreal hFreal hnum
  have hcCast : (c.re:ℂ)=c := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hcReal.symm
  refine ⟨c,hc,hcReal,?_ ,?_ ,?_⟩
  · intro i j hi hj a ha hb
    have hh := hW j hj i (by omega) a hb ha
    have hreal :
        (Nat.choose ((n+1)-1) i:ℂ)^2/
          ((rootMultiplicity a (G.num-C (j:ℂ)*G.denom):ℂ)^2*(Nat.choose r j:ℂ)^2) =
        (((Nat.choose n i:ℝ)^2/
          ((rootMultiplicity a (G.num-C (j:ℂ)*G.denom):ℝ)^2*(Nat.choose r j:ℝ)^2):ℝ):ℂ) := by
      simp only [Nat.add_sub_cancel,Complex.ofReal_div,Complex.ofReal_mul,
        Complex.ofReal_pow,Complex.ofReal_natCast]
    rw [hreal] at hh
    have hres := (congrArg Complex.re hh).trans (Complex.ofReal_re _)
    refine ⟨hres,?_⟩
    have hG0 : G.num-C (j:ℂ)*G.denom≠0 := by
      rw [ratFunc_denom_eq_X_pow G hGroots,← fibrePolynomial]
      exact fibrePolynomial_nonzero G.num G.denom.natDegree hG _
    have hm : 0<rootMultiplicity a (G.num-C (j:ℂ)*G.denom) :=
      (rootMultiplicity_pos hG0).mpr ((mem_roots hG0).mp hb)
    exact upperPoint_bound _ _ _ _
      (by exact_mod_cast Nat.choose_pos hi)
      (by exact_mod_cast Nat.choose_pos hj)
      (by exact_mod_cast hm) hres
  · intro i hi a ha
    exact hEarly i (by omega) a ha
  · let c' : ℝ := (n.factorial:ℝ)/(r.factorial:ℝ)*c.re
    have hcr : c.re≠0 := by
      intro h
      apply hc
      rw [← hcCast,h,Complex.ofReal_zero]
    have hc' : c'≠0 := mul_ne_zero (div_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))) hcr
    have hFm : F.denom.natDegree=0 ∨ F.num.natDegree=2*F.denom.natDegree :=
      hmode.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    obtain ⟨A,B,C₀,hA,hTrace⟩ := actualEulerSquareTraceReal F c' hc' hFroots hF hFm
    refine ⟨A,B,C₀,hA,?_⟩
    intro v
    have hscale : (c':ℂ)=((n.factorial:ℂ)/(r.factorial:ℂ))*c := by
      simp only [c',Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,hcCast]
    simpa only [endpointNormalizedW,Nat.add_sub_cancel,hscale] using hTrace v

/-- Strict convexity of the positive quadratic trace, in a form
requiring no division by the label interval length. -/
theorem positiveQuadratic_chord (A B C₀ n v : ℝ)
    (hA : 0<A) (hv : 0<v) (hn : v<n) :
    n*(A*v^2+B*v+C₀) < (n-v)*C₀+v*(A*n^2+B*n+C₀) := by
  have hpos := mul_pos (mul_pos (mul_pos hA (lt_trans hv hn)) hv) (sub_pos.mpr hn)
  nlinarith only [hpos]


end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperNumeratorConstant_real
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualEulerSquareTraceReal
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualUpperTraceGeometry
#print axioms Conjectures.Erdos.P931.UpperEndpoint.positiveQuadratic_chord
#print axioms Conjectures.Erdos.P931.UpperEndpoint.reciprocal_tangent
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperPoint_bound
