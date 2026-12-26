module
public import Erdos931.Geometry.Disks.StrictDiskTailSigns

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def strictDiskLowerSign (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (P Q : K[X]) : Prop :=
  (0<strictDiskSingletonSlope P Q x → strictDiskGaussRat O x r P Q<1) ∧
  (strictDiskSingletonSlope P Q x<0 → 1<strictDiskGaussRat O x r P Q)

/-- Exact actual pair of cuts for the two rational maps. Every
anchor has stable lower signs, and both upper norms are strictly above
one. All other conditions on the grid may use these actual cuts. -/
theorem strictDisk_both_tail_signs (O : ValuationSubring K) (A : Finset K)
    (β : O.ValueGroup) (hβ : 0<β) (hβ1 : β<1)
    (P Q U V : K[X]) (hPn : P≠0) (hQn : Q≠0) (hUn : U≠0) (hVn : V≠0)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (hPs : P.Splits) (hQs : Q.Splits) (hUs : U.Splits) (hVs : V.Splits)
    (hdegF : Q.natDegree<P.natDegree) (hdegG : V.natDegree<U.natDegree) :
    ∃ r s : O.ValueGroup,strictDiskLowerRadius O A r ∧ strictDiskUpperRadius O A s ∧ r<s ∧
      (∀ x∈A,∀ t : O.ValueGroup,0<t → t≤r →
        strictDiskLowerSign O x t P Q ∧ strictDiskLowerSign O x t U V) ∧
      (∀ x∈A,∀ t : O.ValueGroup,s≤t →
        1<strictDiskGaussRat O x t P Q ∧ 1<strictDiskGaussRat O x t U V) := by
  obtain ⟨r0,s0,hr0,hs0,h0⟩ := strictDisk_tail_radii O A β hβ hβ1
  obtain ⟨rF,hrF,hrF0,hF⟩ := strictDisk_lower_tail_signs O A β hβ hβ1 r0 hr0 P Q hPn hQn hP hQ
  obtain ⟨rG,hrG,hrG0,hG⟩ := strictDisk_lower_tail_signs O A β hβ hβ1 r0 hr0 U V hUn hVn hU hV
  obtain ⟨sF,hsF,hsF0,hF'⟩ := strictDisk_upper_tail_signs O A β hβ hβ1 s0 hs0 P Q hPn hQn hP hQ hPs hQs hdegF
  obtain ⟨sG,hsG,hsG0,hG'⟩ := strictDisk_upper_tail_signs O A β hβ hβ1 s0 hs0 U V hUn hVn hU hV hUs hVs hdegG
  let r := min rF rG
  let s := max sF sG
  have hr : 0<r := lt_min hrF.1 hrG.1
  refine ⟨r,s,strictDisk_lowerRadius_anti O A r rF hrF hr (min_le_left _ _),
    strictDisk_upperRadius_mono O A sF s hsF (le_max_left _ _),?_,?_,?_⟩
  · exact ((min_le_left rF rG).trans_lt hrF0).trans (h0.trans (hsF0.trans_le (le_max_left _ _)))
  · intro x hx t ht htr
    have h1 := hF x hx t ht (htr.trans (min_le_left _ _))
    have h2 := hG x hx t ht (htr.trans (min_le_right _ _))
    exact ⟨⟨h1.1,h1.2.1⟩,⟨h2.1,h2.2.1⟩⟩
  · intro x hx t hst
    exact ⟨hF' x hx t ((le_max_left _ _).trans hst),hG' x hx t ((le_max_right _ _).trans hst)⟩

theorem strictDisk_lowerSign_unit_slope (O : ValuationSubring K) (x : K)
    (r : O.ValueGroup) (P Q : K[X]) (h : strictDiskLowerSign O x r P Q)
    (he : strictDiskGaussRat O x r P Q=1) :
    strictDiskSingletonSlope P Q x=0 := by
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact (h.2 hl).ne' he
  · exact (h.1 hl).ne he

/-- A genuine denominator root of a reduced fraction is negative
singleton slope, whereas an absent denominator root is nonnegative. -/
theorem strictDisk_singleton_coprime_slope (P Q : K[X]) (hP : P≠0) (hQ : Q≠0)
    (hcop : IsCoprime P Q) (x : K) :
    (x∈Q.roots → strictDiskSingletonSlope P Q x<0) ∧
    (x∉Q.roots → 0≤strictDiskSingletonSlope P Q x) ∧
    (x∈P.roots → 0<strictDiskSingletonSlope P Q x) := by
  classical
  have hne : ¬(x∈P.roots∧x∈Q.roots) := by
    rintro ⟨hp,hq⟩
    have he := aeval_ne_zero_of_isCoprime hcop x
    have hz1 := (mem_roots hP).mp hp
    have hz2 := (mem_roots hQ).mp hq
    change P.eval x=0 at hz1
    change Q.eval x=0 at hz2
    rw [aeval_def,aeval_def] at he
    -- evaluation with the identity algebra map is ordinary evaluation.
    simp [eval₂_id,hz1,hz2] at he
  have hpos (R : K[X]) (h : x∈R.roots) : 0<R.rootMultiplicity x := by
    rw [←count_roots,Multiset.count_pos]
    exact h
  have hzero (R : K[X]) (h : x∉R.roots) : R.rootMultiplicity x=0 := by
    rw [←count_roots,Multiset.count_eq_zero]
    exact h
  unfold strictDiskSingletonSlope
  refine ⟨?_,?_,?_⟩
  · intro h
    have h1 := hpos Q h
    have h2 := hzero P (fun hp=>hne ⟨hp,h⟩)
    omega
  · intro h
    rw [hzero Q h]
    omega
  · intro h
    have h1 := hpos P h
    have h2 := hzero Q (fun hq=>hne ⟨h,hq⟩)
    omega

/-- Actual lower-tail comparison is constant on proportional common
pole orders (all signs already true on the entire lower tail). -/
theorem strictDisk_lower_tail_comparison_const (O : ValuationSubring K) (A : Finset K)
    (x : K) (hx : x∈A) (r s : O.ValueGroup) (hr : 0<r) (hrs : r≤s)
    (hs : strictDiskLowerRadius O A s) (P Q U V : K[X])
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ)
    (hFr : strictDiskLowerSign O x r P Q) (hFs : strictDiskLowerSign O x s P Q)
    (hGr : strictDiskLowerSign O x r U V) (hGs : strictDiskLowerSign O x s U V)
    (hFneg : strictDiskSingletonSlope P Q x<0) (hGneg : strictDiskSingletonSlope U V x<0)
    (hprop : (D:ℤ)*strictDiskSingletonSlope P Q x=(M:ℤ)*strictDiskSingletonSlope U V x) :
    strictDiskComparison O x s P Q U V M D=strictDiskComparison O x r P Q U V M D := by
  have hlo := strictDisk_lowerRadius_anti O A r s hs hr hrs
  have he (a : K) (ha : a∈A) :
      strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a := by
    by_cases hz : x=a
    · subst a; left; simp [strictDiskDist]
    · exact Or.inr (hs.2 x hx a ha hz).le
  apply strictDisk_comparison_const O x r s hr.ne' hrs P Q U V
    (fun a ha=>he a (hP a ha)) (fun a ha=>he a (hQ a ha))
    (fun a ha=>he a (hU a ha)) (fun a ha=>he a (hV a ha)) M D
    (hFr.2 hFneg).le (hFs.2 hFneg).le (hGr.2 hGneg).le (hGs.2 hGneg).le
  rw [strictDisk_lower_count O A r hlo x hx P hP,strictDisk_lower_count O A r hlo x hx Q hQ,
    strictDisk_lower_count O A r hlo x hx U hU,strictDisk_lower_count O A r hlo x hx V hV]
  exact hprop

/-- Upper comparison constant on proportional actual infinity pole
orders, with all root distributions retained. -/
theorem strictDisk_upper_tail_comparison_const (O : ValuationSubring K) (A : Finset K)
    (x : K) (hx : x∈A) (r s : O.ValueGroup) (hr : strictDiskUpperRadius O A r) (hrs : r≤s)
    (P Q U V : K[X])
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (hPs : P.Splits) (hQs : Q.Splits) (hUs : U.Splits) (hVs : V.Splits)
    (M D : ℕ)
    (hFr : 1≤strictDiskGaussRat O x r P Q) (hFs : 1≤strictDiskGaussRat O x s P Q)
    (hGr : 1≤strictDiskGaussRat O x r U V) (hGs : 1≤strictDiskGaussRat O x s U V)
    (hprop : (D:ℤ)*((P.natDegree:ℤ)-Q.natDegree)=
      (M:ℤ)*((U.natDegree:ℤ)-V.natDegree)) :
    strictDiskComparison O x s P Q U V M D=strictDiskComparison O x r P Q U V M D := by
  apply strictDisk_comparison_const O x r s hr.1.ne' hrs P Q U V
    (fun a ha=>Or.inl (hr.2 x hx a (hP a ha)).le)
    (fun a ha=>Or.inl (hr.2 x hx a (hQ a ha)).le)
    (fun a ha=>Or.inl (hr.2 x hx a (hU a ha)).le)
    (fun a ha=>Or.inl (hr.2 x hx a (hV a ha)).le) M D hFr hFs hGr hGs
  rw [strictDisk_upper_count O A r hr x hx P hP hPs,strictDisk_upper_count O A r hr x hx Q hQ hQs,
    strictDisk_upper_count O A r hr x hx U hU hUs,strictDisk_upper_count O A r hr x hx V hV hVs]
  exact hprop

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_both_tail_signs
#print axioms Conjectures.Erdos.P931.strictDisk_lowerSign_unit_slope
#print axioms Conjectures.Erdos.P931.strictDisk_singleton_coprime_slope
#print axioms Conjectures.Erdos.P931.strictDisk_lower_tail_comparison_const
#print axioms Conjectures.Erdos.P931.strictDisk_upper_tail_comparison_const
