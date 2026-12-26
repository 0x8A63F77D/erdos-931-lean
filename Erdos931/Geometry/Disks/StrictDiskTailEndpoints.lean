module
public import Erdos931.Geometry.Disks.StrictDiskComparisonSlope
public import Erdos931.Geometry.Disks.StrictDiskValueThreshold

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Uniform radius bounds in an arbitrary nontrivially valued field.
No rank-one, Archimedean or sequential limiting argument. -/
def strictDiskLowerRadius (O : ValuationSubring K) (A : Finset K) (r : O.ValueGroup) : Prop :=
  0<r ∧ ∀ x∈A,∀ y∈A,x≠y→ r <strictDiskDist O x y

def strictDiskUpperRadius (O : ValuationSubring K) (A : Finset K) (r : O.ValueGroup) : Prop :=
  0<r ∧ ∀ x∈A,∀ y∈A,strictDiskDist O x y<r

theorem strictDisk_dist_pos (O : ValuationSubring K) (x y : K) (h : x≠y) :
    0<strictDiskDist O x y := by
  unfold strictDiskDist
  exact pos_iff_ne_zero.mpr (O.valuation.ne_zero_iff.mpr (sub_ne_zero.mpr h))

theorem strictDisk_lowerRadius_anti (O : ValuationSubring K) (A : Finset K) (r s : O.ValueGroup)
    (hs : strictDiskLowerRadius O A s) (hr : 0<r) (hrs : r≤s) :
    strictDiskLowerRadius O A r :=
  ⟨hr,fun x hx y hy hxy=>hrs.trans_lt (hs.2 x hx y hy hxy)⟩

theorem strictDisk_upperRadius_mono (O : ValuationSubring K) (A : Finset K) (r s : O.ValueGroup)
    (hr : strictDiskUpperRadius O A r) (hrs : r≤s) :
    strictDiskUpperRadius O A s :=
  ⟨hr.1.trans_le hrs,fun x hx y hy=>(hr.2 x hx y hy).trans_le hrs⟩

theorem strictDisk_finite_lower (O : ValuationSubring K) (β : O.ValueGroup)
    (hβ : 0<β) (hβ1 : β<1) (S : Finset O.ValueGroup) :
    ∃ r : O.ValueGroup,0<r ∧ ∀ a∈S,a≠0→ r <a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨β,hβ,by simp⟩
  | insert a S ha ih =>
    obtain ⟨r,hr,hs⟩ := ih
    by_cases hz : a=0
    · exact ⟨r,hr,fun b hb hbn=>hs b ((Finset.mem_insert.mp hb).resolve_left (fun h=>hbn (h.trans hz))) hbn⟩
    · let t := β*min a r
      have ht : 0<t := mul_pos hβ (lt_min (pos_iff_ne_zero.mpr hz) hr)
      have hlt : t<min a r := by
        dsimp [t]
        simpa only [one_mul] using (mul_lt_mul_of_pos_right hβ1 (lt_min (pos_iff_ne_zero.mpr hz) hr))
      refine ⟨t,ht,?_⟩
      intro b hb hbn
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hlt.trans_le (min_le_left _ _)
      · exact (hlt.trans_le (min_le_right _ _)).trans (hs b hb hbn)

theorem strictDisk_finite_upper (O : ValuationSubring K) (β : O.ValueGroup)
    (hβ : 0<β) (hβ1 : β<1) (S : Finset O.ValueGroup) :
    ∃ r : O.ValueGroup,0<r ∧ ∀ a∈S,a<r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨β,hβ,by simp⟩
  | insert a S ha ih =>
    obtain ⟨r,hr,hs⟩ := ih
    let t := β⁻¹*max a r
    have hi : 1<β⁻¹ := by rw [←one_div,lt_div_iff₀ hβ,one_mul]; exact hβ1
    have hlt : max a r<t := by
      dsimp [t]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hi (hr.trans_le (le_max_right a r))
    refine ⟨t,(hr.trans_le (le_max_right _ _)).trans hlt,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (le_max_left _ _).trans_lt hlt
    · exact ((hs b hb).trans_le (le_max_right _ _)).trans hlt

theorem strictDisk_tail_radii (O : ValuationSubring K) (A : Finset K)
    (β : O.ValueGroup) (hβ : 0<β) (hβ1 : β<1) :
    ∃ r s : O.ValueGroup,strictDiskLowerRadius O A r ∧ strictDiskUpperRadius O A s ∧ r<s := by
  classical
  let S := ((A.product A).image fun xy=>strictDiskDist O xy.1 xy.2) ∪ {1}
  obtain ⟨r,hr,hlo⟩ := strictDisk_finite_lower O β hβ hβ1 S
  obtain ⟨s,hs,hhi⟩ := strictDisk_finite_upper O β hβ hβ1 S
  have hm (x y : K) (hx : x∈A) (hy : y∈A) : strictDiskDist O x y∈S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  refine ⟨r,s,⟨hr,?_⟩,⟨hs,?_⟩,?_⟩
  · intro x hx y hy hxy
    exact hlo _ (hm x y hx hy) (strictDisk_dist_pos O x y hxy).ne'
  · intro x hx y hy
    exact hhi _ (hm x y hx hy)
  · have h1 : (1:O.ValueGroup)∈S := Finset.mem_union_right _ (by simp)
    exact (hlo 1 h1 one_ne_zero).trans (hhi 1 h1)

/-- All lower-tail root counts are the actual multiplicities at the
single anchor; all upper-tail root counts are the whole root count. -/
theorem strictDisk_lower_count (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (hr : strictDiskLowerRadius O A r)
    (x : K) (hx : x∈A) (P : K[X]) (hP : ∀ a∈P.roots,a∈A) :
    strictDiskInnerCount O x r P.roots=P.rootMultiplicity x := by
  classical
  unfold strictDiskInnerCount
  rw [←count_roots,Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro a ha
  constructor
  · intro h
    by_contra! hn
    exact (hr.2 x hx a (hP a ha) hn).not_ge h
  · intro h
    subst a
    simp [strictDiskDist]

theorem strictDisk_upper_count (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (hr : strictDiskUpperRadius O A r)
    (x : K) (hx : x∈A) (P : K[X]) (hP : ∀ a∈P.roots,a∈A) (hPs : P.Splits) :
    strictDiskInnerCount O x r P.roots=P.natDegree := by
  classical
  unfold strictDiskInnerCount
  rw [Multiset.filter_eq_self.mpr (fun a ha=>(hr.2 x hx a (hP a ha)).le)]
  exact hPs.natDegree_eq_card_roots.symm

/-- The exact signed radial slopes at the two ends, stable on the
complete corresponding annuli. -/
theorem strictDisk_lower_tail_slope (O : ValuationSubring K) (A : Finset K)
    (x : K) (hx : x∈A) (r s : O.ValueGroup) (hr : 0<r) (hrs : r≤s)
    (hs : strictDiskLowerRadius O A s) (P Q : K[X])
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A) :
    strictDiskGaussRat O x s P Q =
      (s/r)^((P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x)*strictDiskGaussRat O x r P Q := by
  have hlo := strictDisk_lowerRadius_anti O A r s hs hr hrs
  have he (a : K) (ha : a∈A) :
      strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a := by
    by_cases hz : x=a
    · subst a; left; simp [strictDiskDist]
    · exact Or.inr (hs.2 x hx a ha hz).le
  rw [strictDisk_gaussRat_slope O x r s hr.ne' hrs P Q
    (fun a ha=>he a (hP a ha)) (fun a ha=>he a (hQ a ha)),
      strictDisk_lower_count O A r hlo x hx P hP,strictDisk_lower_count O A r hlo x hx Q hQ]

theorem strictDisk_upper_tail_slope (O : ValuationSubring K) (A : Finset K)
    (x : K) (hx : x∈A) (r s : O.ValueGroup) (hr : strictDiskUpperRadius O A r) (hrs : r≤s)
    (P Q : K[X]) (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hPs : P.Splits) (hQs : Q.Splits) :
    strictDiskGaussRat O x s P Q =
      (s/r)^((P.natDegree:ℤ)-Q.natDegree)*strictDiskGaussRat O x r P Q := by
  rw [strictDisk_gaussRat_slope O x r s hr.1.ne' hrs P Q
    (fun a ha=>Or.inl (hr.2 x hx a (hP a ha)).le) (fun a ha=>Or.inl (hr.2 x hx a (hQ a ha)).le),
      strictDisk_upper_count O A r hr x hx P hP hPs,strictDisk_upper_count O A r hr x hx Q hQ hQs]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_tail_radii
#print axioms Conjectures.Erdos.P931.strictDisk_lower_count
#print axioms Conjectures.Erdos.P931.strictDisk_upper_count
#print axioms Conjectures.Erdos.P931.strictDisk_lower_tail_slope
#print axioms Conjectures.Erdos.P931.strictDisk_upper_tail_slope
