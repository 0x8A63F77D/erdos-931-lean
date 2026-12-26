module
public import Erdos931.Geometry.Disks.StrictDiskUniqueCrossing

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def strictDiskCrossingPoint (O : ValuationSubring K) (x : K)
    (P Q : K[X]) (r s : O.ValueGroup) : O.ValueGroup := by
  classical
  exact if h : ∃ t,r<t ∧ t<s ∧ strictDiskGaussRat O x t P Q=1 then h.choose else r

theorem strictDisk_crossingPoint_bounds (O : ValuationSubring K) (x : K)
    (P Q : K[X]) (r s : O.ValueGroup) :
    r≤strictDiskCrossingPoint O x P Q r s ∧
      strictDiskCrossingPoint O x P Q r s≤max r s := by
  classical
  unfold strictDiskCrossingPoint
  split_ifs with h
  · exact ⟨h.choose_spec.1.le,h.choose_spec.2.1.le.trans (le_max_right _ _)⟩
  · exact ⟨le_rfl,le_max_left _ _⟩

/-- Include all possible chosen unit crossings for every anchor,
map, and pair of base radii. This finite refinement is quadratic
in the base radius count (and works without real logs). -/
def strictDiskRefinedGrid (O : ValuationSubring K) (A : Finset K)
    (F : Finset (K[X]×K[X])) (R : Finset O.ValueGroup) : Finset O.ValueGroup := by
  classical
  exact R ∪ ((A.product (F.product (R.product R))).image (fun t=>
    strictDiskCrossingPoint O t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2))

theorem strictDisk_refined_base_subset (O : ValuationSubring K) (A : Finset K)
    (F : Finset (K[X]×K[X])) (R : Finset O.ValueGroup) :
    R⊆strictDiskRefinedGrid O A F R := by
  classical
  exact Finset.subset_union_left

theorem strictDisk_refined_bracket (O : ValuationSubring K) (A : Finset K)
    (F : Finset (K[X]×K[X])) (R : Finset O.ValueGroup)
    (t : O.ValueGroup) (ht : t∈strictDiskRefinedGrid O A F R) :
    (∃ r∈R,r≤t) ∧ (∃ s∈R,t≤s) := by
  classical
  rcases Finset.mem_union.mp ht with ht|ht
  · exact ⟨⟨t,ht,le_rfl⟩,⟨t,ht,le_rfl⟩⟩
  · obtain ⟨⟨x,⟨⟨P,Q⟩,⟨r,s⟩⟩⟩,hm,rfl⟩:=Finset.mem_image.mp ht
    have hr := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hm).2).2).1
    have hs := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hm).2).2).2
    obtain ⟨h₁,h₂⟩:=strictDisk_crossingPoint_bounds O x P Q r s
    refine ⟨⟨r,hr,h₁⟩,?_⟩
    rcases le_total r s with h|h
    · exact ⟨s,hs,h₂.trans_eq (max_eq_right h)⟩
    · exact ⟨r,hr,h₂.trans_eq (max_eq_left h)⟩

/-- Any consecutive pair of refined radii is contained in a
consecutive pair of base radii. -/
theorem strictDisk_refined_bracket_pair (O : ValuationSubring K) (A : Finset K)
    (F : Finset (K[X]×K[X])) (R : Finset O.ValueGroup)
    (t u : O.ValueGroup) (ht : t∈strictDiskRefinedGrid O A F R)
    (hu : u∈strictDiskRefinedGrid O A F R) (_htu : t<u)
    (hgap : ∀ v∈strictDiskRefinedGrid O A F R,¬(t<v ∧ v<u)) :
    ∃ r∈R,∃ s∈R,r≤t ∧ u≤s ∧ ∀ v∈R,¬(r<v ∧ v<s) := by
  classical
  obtain ⟨⟨r₀,hr₀,hr₀t⟩,_⟩:=strictDisk_refined_bracket O A F R t ht
  obtain ⟨_,⟨s₀,hs₀,hus₀⟩⟩:=strictDisk_refined_bracket O A F R u hu
  let L := R.filter (fun r=>r≤t)
  let U := R.filter (fun s=>u≤s)
  obtain ⟨r,hr,hmax⟩:=Finset.exists_max_image L id
    ⟨r₀,Finset.mem_filter.mpr ⟨hr₀,hr₀t⟩⟩
  obtain ⟨s,hs,hmin⟩:=Finset.exists_min_image U id
    ⟨s₀,Finset.mem_filter.mpr ⟨hs₀,hus₀⟩⟩
  obtain ⟨hrR,hrt⟩:=Finset.mem_filter.mp hr
  obtain ⟨hsR,hus⟩:=Finset.mem_filter.mp hs
  refine ⟨r,hrR,s,hsR,hrt,hus,?_⟩
  intro v hv hv'
  by_cases hvt : v≤t
  · exact hv'.1.not_ge (hmax v (Finset.mem_filter.mpr ⟨hv,hvt⟩))
  · by_cases huv : u≤v
    · exact hv'.2.not_ge (hmin v (Finset.mem_filter.mpr ⟨hv,huv⟩))
    · exact hgap v (strictDisk_refined_base_subset O A F R hv)
        ⟨lt_of_not_ge hvt,lt_of_not_ge huv⟩

variable [IsAlgClosed K]

/-- The exact finite refinement never leaves a strict unit crossing
between consecutive levels, provided all original anchor distances
were base levels (or zero), and original map roots are anchors. -/
theorem strictDisk_refined_no_crossing (O : ValuationSubring K)
    (A : Finset K) (F : Finset (K[X]×K[X])) (R : Finset O.ValueGroup)
    (hR : ∀ r∈R,r≠0)
    (hDist : ∀ x∈A,∀ y∈A,strictDiskDist O x y=0 ∨ strictDiskDist O x y∈R)
    (x : K) (hx : x∈A) (P Q : K[X]) (hf : (P,Q)∈F) (hP : P≠0) (hQ : Q≠0)
    (hp : ∀ a∈P.roots,a∈A) (hq : ∀ a∈Q.roots,a∈A)
    (t u : O.ValueGroup) (ht : t∈strictDiskRefinedGrid O A F R)
    (hu : u∈strictDiskRefinedGrid O A F R) (htu : t<u)
    (hgap : ∀ v∈strictDiskRefinedGrid O A F R,¬(t<v ∧ v<u)) :
    ¬(strictDiskGaussRat O x t P Q<1 ∧ 1<strictDiskGaussRat O x u P Q ∨
      strictDiskGaussRat O x u P Q<1 ∧ 1<strictDiskGaussRat O x t P Q) := by
  classical
  intro hcross
  obtain ⟨r,hr,s,hs,hrt,hus,hbase⟩:=strictDisk_refined_bracket_pair O A F R t u ht hu htu hgap
  have hrs := hrt.trans (htu.le.trans hus)
  have hRootGap (a : K) (ha : a∈A) : strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a := by
    rcases hDist x hx a ha with he|he
    · rw [he];exact Or.inl zero_le
    · by_contra! h
      exact hbase _ he h
  have hpg := fun a ha=>hRootGap a (hp a ha)
  have hqg := fun a ha=>hRootGap a (hq a ha)
  have ht0 : t≠0 := ((pos_iff_ne_zero.mpr (hR r hr)).trans_le hrt).ne'
  have htg := strictDisk_gaussRat_range O x r t s (hR r hr) hrt (htu.le.trans hus) P Q hpg hqg
  have hug := strictDisk_gaussRat_range O x r u s (hR r hr) (hrt.trans htu.le) hus P Q hpg hqg
  have hbasecross : strictDiskGaussRat O x r P Q<1 ∧ 1<strictDiskGaussRat O x s P Q ∨
      strictDiskGaussRat O x s P Q<1 ∧ 1<strictDiskGaussRat O x r P Q := by
    rcases hcross with h|h
    · have hmin := htg.1.trans_lt h.1
      have hmax := h.2.trans_le hug.2
      rcases min_lt_iff.mp hmin with hl|hl <;> rcases lt_max_iff.mp hmax with hh|hh
      · exact False.elim (hl.not_ge hh.le)
      · exact Or.inl ⟨hl,hh⟩
      · exact Or.inr ⟨hl,hh⟩
      · exact False.elim (hl.not_ge hh.le)
    · have hmin := hug.1.trans_lt h.1
      have hmax := h.2.trans_le htg.2
      rcases min_lt_iff.mp hmin with hl|hl <;> rcases lt_max_iff.mp hmax with hh|hh
      · exact False.elim (hl.not_ge hh.le)
      · exact Or.inl ⟨hl,hh⟩
      · exact Or.inr ⟨hl,hh⟩
      · exact False.elim (hl.not_ge hh.le)
  obtain ⟨v,hrv,hvs,hv,huniq⟩:=strictDisk_strict_crossing O x r s (hR r hr) hrs P Q hP hQ hpg hqg hbasecross
  obtain ⟨w,htw,hwu,hw,_⟩:=strictDisk_strict_crossing O x t u ht0 htu.le P Q hP hQ
    (fun a ha=>(hpg a ha).imp (fun hh=>hh.trans hrt) (fun hh=>hus.trans hh))
    (fun a ha=>(hqg a ha).imp (fun hh=>hh.trans hrt) (fun hh=>hus.trans hh)) hcross
  have hwv := huniq w (hrt.trans htw.le) (hwu.le.trans hus) hw
  have he : ∃ a,r<a ∧ a<s ∧ strictDiskGaussRat O x a P Q=1 := ⟨v,hrv,hvs,hv⟩
  have hchosen : strictDiskCrossingPoint O x P Q r s=v := by
    unfold strictDiskCrossingPoint
    rw [dite_eq_left he]
    exact huniq _ he.choose_spec.1.le he.choose_spec.2.1.le he.choose_spec.2.2
  have hvref : v∈strictDiskRefinedGrid O A F R := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(x,((P,Q),(r,s))),Finset.mem_product.mpr
      ⟨hx,Finset.mem_product.mpr ⟨hf,Finset.mem_product.mpr ⟨hr,hs⟩⟩⟩,hchosen⟩
  exact hgap v hvref ⟨hwv ▸ htw,hwv ▸ hwu⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_crossingPoint_bounds
#print axioms Conjectures.Erdos.P931.strictDisk_refined_base_subset
#print axioms Conjectures.Erdos.P931.strictDisk_refined_bracket
#print axioms Conjectures.Erdos.P931.strictDisk_refined_bracket_pair
#print axioms Conjectures.Erdos.P931.strictDisk_refined_no_crossing
