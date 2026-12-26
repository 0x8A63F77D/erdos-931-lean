module
public import Erdos931.Geometry.Projective.ProjectiveTransportSets
public import Erdos931.Integer.IntegerLeadingRational

@[expose] public section

/-!
# Actual single projective pole to integer-slope polynomial trace

The genuine rational functions on the original projective line are
reparameterized by the already verified projective pullback. Their
sole common pole becomes infinity. A reduced denominator with no
finite roots over an algebraically closed field is forced to be
one. We identify *actual* projective integer-label marks with the
finite lifted root sets of the resulting reduced numerators. This
supplies all the geometric hypotheses of the rational leading
ratio theorem, without assuming the input functions are polynomials.

This is a bridge to the characteristic-zero input of the single
pole integer-jet-projective test, not the tied coefficient divisor
criterion or its modular rank checks.
-/
namespace Conjectures.Erdos.P931.IntegerProjectiveBridge

open Polynomial ProjectiveTransport IntegerLeadingRational
noncomputable section

variable {K : Type*} [Field K]

/-- An actual reduced fraction with denominator one equals its
numerator under the polynomial algebra embedding. -/
theorem eq_polynomial_of_denom_one (f : RatFunc K) (hden : f.denom=1) :
    f = algebraMap K[X] (RatFunc K) f.num := by
  calc
    f = algebraMap K[X] (RatFunc K) f.num /
        algebraMap K[X] (RatFunc K) f.denom := (RatFunc.num_div_denom f).symm
    _ = _ := by rw [hden,map_one,div_one]

variable [DecidableEq K] [IsAlgClosed K]

/-- The sole genuine pole at infinity implies that the reduced
denominator is one, rather than postulating a polynomial input. -/
theorem denom_one_of_sole_infinity (f : RatFunc K)
    (hp : pPoles f={none}) : f.denom=1 := by
  have hr : f.denom.roots=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have hmem : some a∈pPoles f := by
      unfold pPoles
      split <;> simp [Multiset.mem_toFinset.mpr ha]
    rw [hp,Finset.mem_singleton] at hmem
    cases hmem
  have hd : f.denom.natDegree=0 := by
    rw [← IsAlgClosed.card_roots_eq_natDegree,hr,Multiset.card_zero]
  exact (RatFunc.monic_denom f).natDegree_eq_zero.mp hd

omit [DecidableEq K] [IsAlgClosed K] in
theorem degree_eq_num_of_denom_one (f : RatFunc K) (hden : f.denom=1) :
    pDegree f=(f.num.natDegree:ℤ) := by
  unfold pDegree
  rw [hden,natDegree_one,Nat.cast_zero,max_eq_left (by positivity)]

omit [IsAlgClosed K] in
/-- All projective zeros of a label-shifted polynomial fraction are
exactly the finite lifted roots of its actual shifted numerator. -/
theorem zeros_integerPoly (f : RatFunc K) (hden : f.denom=1) (c : K) :
    pZeros (f-RatFunc.C c)=finiteLift ((f.num-C c).roots.toFinset) := by
  have hpoly := eq_polynomial_of_denom_one f hden
  have he : f-RatFunc.C c=algebraMap K[X] (RatFunc K) (f.num-C c) := by
    calc
      _ = algebraMap K[X] (RatFunc K) f.num-RatFunc.C c :=
        congrArg (fun u : RatFunc K => u-RatFunc.C c) hpoly
      _ = _ := by rw [map_sub,RatFunc.algebraMap_C]
  have hn : ¬0<pOrder none (algebraMap K[X] (RatFunc K) (f.num-C c)) := by
    change ¬0 < -(RatFunc.intDegree (algebraMap K[X] (RatFunc K) (f.num-C c)))
    rw [RatFunc.intDegree_polynomial,natDegree_sub_C]
    omega
  rw [he,pZeros,ite_eq_right hn,RatFunc.num_algebraMap]

omit [IsAlgClosed K] in
/-- Identity of the actual projective marks and the actual root sets
used in the polynomial rationality theorem. The integer labels are
cast to the same coefficient field, with no change to the curve. -/
theorem marks_integerPoly (f : RatFunc K)
    (I : Finset ℤ) (hden : f.denom=1) :
    pMarks f (I.image fun i : ℤ => (i:K))=finiteLift (integerMarks f.num I) := by
  ext P
  cases P with
  | none =>
    constructor
    · intro h
      obtain ⟨c,_hc,hc'⟩ := Finset.mem_biUnion.mp h
      rw [zeros_integerPoly f hden c] at hc'
      exact False.elim ((none_not_mem_lift _) hc')
    · intro h
      exact False.elim ((none_not_mem_lift _) h)
  | some a =>
    rw [some_mem_lift]
    constructor
    · intro h
      obtain ⟨c,hc,hP⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      rw [zeros_integerPoly f hden (i:K),some_mem_lift] at hP
      exact Finset.mem_biUnion.mpr ⟨i,hi,hP⟩
    · intro h
      obtain ⟨i,hi,hP⟩ := Finset.mem_biUnion.mp h
      refine Finset.mem_biUnion.mpr ⟨(i:K),Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
      rw [zeros_integerPoly f hden (i:K),some_mem_lift]
      exact hP

omit [Field K] [IsAlgClosed K] in
theorem lift_sdiff_card (A B : Finset K) :
    (finiteLift A \ finiteLift B).card=(A\B).card := by
  unfold finiteLift
  rw [← Finset.map_sdiff,Finset.card_map]

/-- The already verified projective pullback maps the actual sole
pole to infinity. This follows from the point equivalence, not an
assumption about the image denominator. -/
theorem solePole_parameterChange (f : RatFunc K) (base : Point K)
    (hf : f≠0) (hp : pPoles f={base}) :
    pPoles (parameterChange base f)={none} := by
  let e := (pointChange base).toEmbedding
  apply Finset.map_injective e
  calc
    _ = pPoles f := pPoles_change base hf
    _ = {base} := hp
    _ = ({none} : Finset (Point K)).map e := by simp [e,pointChange_infinity]

/-- Genuine projective single-pole input with integer labels yields
the rational top-weight variable of the normalized actual maps.
The projective early-only budget is weaker than the symmetric
difference ≤1 in the intended application. No polynomial or
rational-coefficient hypothesis on f,g is imposed. -/
theorem rational_leading_ratio_projective [CharZero K]
    (f g : RatFunc K) (base : Point K) (I J : Finset ℤ) (d : ℕ)
    (hf : ∀ c : K,f≠RatFunc.C c) (hg : ∀ c : K,g≠RatFunc.C c)
    (hpf : pPoles f={base}) (hpg : pPoles g={base})
    (hd : 0<d) (hdeg : pDegree g=(d:ℤ)*pDegree f)
    (hsize : d+1<I.card)
    (hbad : (pMarks f (I.image fun i : ℤ => (i:K)) \
       pMarks g (J.image fun j : ℤ => (j:K))).card≤1) :
    ∃ q : ℚ, q≠0 ∧ algebraMap ℚ K q =
      (parameterChange base g).num.leadingCoeff /
        (parameterChange base f).num.leadingCoeff^d := by
  have hf0 : f≠0 := by simpa only [map_zero] using hf 0
  have hg0 : g≠0 := by simpa only [map_zero] using hg 0
  let F := parameterChange base f
  let G := parameterChange base g
  have hpF : pPoles F={none} := solePole_parameterChange f base hf0 hpf
  have hpG : pPoles G={none} := solePole_parameterChange g base hg0 hpg
  have hdenF : F.denom=1 := denom_one_of_sole_infinity F hpF
  have hdenG : G.denom=1 := denom_one_of_sole_infinity G hpG
  have hFdeg : pDegree F=(F.num.natDegree:ℤ) :=
    degree_eq_num_of_denom_one F hdenF
  have hGdeg : pDegree G=(G.num.natDegree:ℤ) :=
    degree_eq_num_of_denom_one G hdenG
  have hFpos : 0<F.num.natDegree := by
    have h := pDegree_pos F (parameterChange_nonConstant base f hf)
    rw [hFdeg] at h
    exact_mod_cast h
  have hdegZ : (G.num.natDegree:ℤ)=(d:ℤ)*(F.num.natDegree:ℤ) := calc
    _ = pDegree G := hGdeg.symm
    _ = pDegree g := pDegree_change base hg0
    _ = (d:ℤ)*pDegree f := hdeg
    _ = (d:ℤ)*pDegree F :=
      congrArg (fun t : ℤ => (d:ℤ)*t) (pDegree_change base hf0).symm
    _ = _ := by rw [hFdeg]
  have hdegN : G.num.natDegree=d*F.num.natDegree := by exact_mod_cast hdegZ
  let e := (pointChange base).toEmbedding
  have hMF : (pMarks F (I.image fun i : ℤ => (i:K))).map e =
      pMarks f (I.image fun i : ℤ => (i:K)) := pMarks_change base hf _
  have hMG : (pMarks G (J.image fun j : ℤ => (j:K))).map e =
      pMarks g (J.image fun j : ℤ => (j:K)) := pMarks_change base hg _
  have hbad' : (pMarks F (I.image fun i : ℤ => (i:K)) \
      pMarks G (J.image fun j : ℤ => (j:K))).card≤1 := by
    rw [← hMF,← hMG,← Finset.map_sdiff,Finset.card_map] at hbad
    exact hbad
  have hpol : (integerMarks F.num I \ integerMarks G.num J).card≤1 := by
    rw [marks_integerPoly F I hdenF,marks_integerPoly G J hdenG,
      lift_sdiff_card] at hbad'
    exact hbad'
  exact rational_leading_ratio_one_hole F.num G.num I J d hFpos hd hdegN hsize hpol

end
end Conjectures.Erdos.P931.IntegerProjectiveBridge

#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.eq_polynomial_of_denom_one
#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.denom_one_of_sole_infinity
#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.degree_eq_num_of_denom_one
#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.zeros_integerPoly
#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.marks_integerPoly
#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.lift_sdiff_card
#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.solePole_parameterChange
#print axioms Conjectures.Erdos.P931.IntegerProjectiveBridge.rational_leading_ratio_projective
