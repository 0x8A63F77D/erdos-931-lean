module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleSaturation

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

/-- Explicit polynomial marked set for an interval of integer labels. -/
@[expose] def comparableIntervalMarks (p : ℂ[X]) (k : ℕ) : Finset ℂ :=
  (Finset.range k).biUnion fun j=>(p-C (j:ℂ)).roots.toFinset

@[expose] def comparableComplete (p g : ℂ[X]) (l : ℕ) (j : ℕ) : Prop :=
  ∀ a∈(p-C (j:ℂ)).roots.toFinset,a∈comparableIntervalMarks g l

theorem comparable_fibre_eval (p : ℂ[X]) (hp : 0<p.natDegree) (x a : ℂ)
    (ha : a∈(p-C x).roots.toFinset) : p.eval a=x := by
  have hne : p-C x≠0 := by
    intro h
    have e := congrArg natDegree h
    rw [natDegree_sub_C,natDegree_zero] at e
    omega
  exact sub_eq_zero.mp (by
    simpa only [IsRoot,eval_sub,eval_C] using
      (mem_roots hne).mp (Multiset.mem_toFinset.mp ha))

theorem comparable_mark_bounds (g : ℂ[X]) (hg : 0<g.natDegree) (l : ℕ)
    (a : ℂ) (ha : a∈comparableIntervalMarks g l) :
    0≤(g.eval a).re ∧ (g.eval a).re≤(l:ℝ)-1 ∧ (g.eval a).im=0 := by
  unfold comparableIntervalMarks at ha
  obtain ⟨j,hj,ha⟩ := Finset.mem_biUnion.mp ha
  rw [comparable_fibre_eval g hg _ _ ha]
  have hj' : j+1≤l := Finset.mem_range.mp hj
  have he : (j:ℝ)+1≤l := by exact_mod_cast hj'
  exact ⟨by simp,by simp only [Complex.natCast_re]; linarith,by simp⟩

/-- At most one missing early point implies at most one incomplete
early label, because different fibres are disjoint. -/
theorem comparable_only_one_incomplete (p g : ℂ[X]) (hp : 0<p.natDegree)
    (k l j : ℕ) (hj : j<k)
    (hb : (comparableIntervalMarks p k \ comparableIntervalMarks g l).card≤1)
    (hincomplete : ¬comparableComplete p g l j) :
    ∀ q<k,q≠j→comparableComplete p g l q := by
  classical
  unfold comparableComplete at hincomplete
  push Not at hincomplete
  obtain ⟨a,ha,hn⟩ := hincomplete
  have ham : a∈comparableIntervalMarks p k:=Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,ha⟩
  have hex := Finset.mem_sdiff.mpr ⟨ham,hn⟩
  intro q hq hqj b hbr
  by_contra hbn
  have hbm : b∈comparableIntervalMarks p k:=Finset.mem_biUnion.mpr ⟨q,Finset.mem_range.mpr hq,hbr⟩
  have hbex := Finset.mem_sdiff.mpr ⟨hbm,hbn⟩
  have hab : a=b := Finset.card_le_one.mp hb a hex b hbex
  have ea := comparable_fibre_eval p hp _ _ ha
  have eb := comparable_fibre_eval p hp _ _ hbr
  rw [hab] at ea
  exact hqj (Nat.cast_injective (eb.symm.trans ea))

/-- Complete ends give a slope-width bound, including the shortened
early interval when one extreme label is incomplete. -/
theorem comparable_complete_label_width (p g : ℂ[X]) (hp : 0<p.natDegree)
    (hdeg : g.natDegree=p.natDegree) (l x y : ℕ)
    (hx : comparableComplete p g l x) (hy : comparableComplete p g l y) :
    (g.leadingCoeff/p.leadingCoeff).re*((y:ℝ)-(x:ℝ))≤(l:ℝ)-1 := by
  have hg : 0<g.natDegree := by omega
  have hlo : ∀ a∈(p-C ((x:ℝ):ℂ)).roots.toFinset,(0:ℝ)≤(g.eval a).re := by
    intro a ha
    exact (comparable_mark_bounds g hg l a (hx a (by simpa using ha))).1
  have hhi : ∀ a∈(p-C ((y:ℝ):ℂ)).roots.toFinset,(g.eval a).re≤(l:ℝ)-1 := by
    intro a ha
    exact (comparable_mark_bounds g hg l a (hy a (by simpa using ha))).2.1
  simpa only [sub_zero] using (comparable_complete_extremes p g hp hdeg x y 0 ((l:ℝ)-1) hlo hhi).1

/-- If the first and last labels of a consecutive complete subgrid
span exactly the late width, comparable growth forces a translation. -/
theorem comparable_complete_label_translation (p g : ℂ[X]) (hp : 0<p.natDegree)
    (hdeg : g.natDegree=p.natDegree) (l x y : ℕ)
    (hxy : x<y) (hspan : y+1=x+l)
    (hc : 1≤(g.leadingCoeff/p.leadingCoeff).re)
    (hx : comparableComplete p g l x) (hy : comparableComplete p g l y) :
    g=p+C (-(x:ℂ)) := by
  have hg : 0<g.natDegree := by omega
  have hlo : ∀ a∈(p-C ((x:ℝ):ℂ)).roots.toFinset,(0:ℝ)≤(g.eval a).re ∧ (g.eval a).im=0 := by
    intro a ha
    have e := comparable_mark_bounds g hg l a (hx a (by simpa using ha))
    exact ⟨e.1,e.2.2⟩
  have hhi : ∀ a∈(p-C ((y:ℝ):ℂ)).roots.toFinset,(g.eval a).re≤(l:ℝ)-1 ∧ (g.eval a).im=0 := by
    intro a ha
    have e := comparable_mark_bounds g hg l a (hy a (by simpa using ha))
    exact e.2
  have hspan' : (y:ℝ)+1=x+l := by exact_mod_cast hspan
  have e := comparable_equal_width_rigid p g hp hdeg x y 0 ((l:ℝ)-1)
    (by exact_mod_cast hxy) (by linarith only [hspan']) hc hlo hhi
  simpa using e

/-- The complete-extreme and shortened-extreme branches of the paper:
either the maps are a trivial constant translation, or the lengths
are equal and the sole incomplete early label is extreme. -/
theorem comparable_singlePole_extreme_reduction (p g : ℂ[X])
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree)
    (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hc : 1≤(g.leadingCoeff/p.leadingCoeff).re)
    (hb : (comparableIntervalMarks p k \ comparableIntervalMarks g l).card≤1) :
    (∃ b∈({(0:ℂ),-1}:Finset ℂ),g=p+C b) ∨
      (k=l ∧ (¬comparableComplete p g l 0 ∨ ¬comparableComplete p g l (k-1))) := by
  classical
  have hk : 3≤k := hl.trans hkl
  by_cases hx : comparableComplete p g l 0
  · by_cases hy : comparableComplete p g l (k-1)
    · have H := comparable_complete_label_width p g hp hdeg l 0 (k-1) hx hy
      have hspan : (↑(k-1):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k)]; simp
      rw [hspan,Nat.cast_zero,sub_zero] at H
      have h0 : 0≤(k:ℝ)-1 := by
        have he : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
        linarith
      have h1 := mul_le_mul_of_nonneg_right hc h0
      have hle : (k:ℝ)≤l := by linarith only [H,h1]
      have heq : k=l := le_antisymm (by exact_mod_cast hle) hkl
      left
      refine ⟨0,by simp,?_⟩
      simpa using comparable_complete_label_translation p g hp hdeg l 0 (k-1)
        (by omega) (by omega) hc hx hy
    · have hcomplete := comparable_only_one_incomplete p g hp k l (k-1) (by omega) hb hy
      have hz := hcomplete (k-2) (by omega) (by omega)
      have H := comparable_complete_label_width p g hp hdeg l 0 (k-2) hx hz
      have hspan : (↑(k-2):ℝ)=(k:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2≤k)]; simp
      rw [hspan,Nat.cast_zero,sub_zero] at H
      have h0 : 0≤(k:ℝ)-2 := by
        have he : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
        linarith
      have h1 := mul_le_mul_of_nonneg_right hc h0
      have hle : (k:ℝ)≤l+1 := by linarith only [H,h1]
      have hle' : k≤l+1 := by exact_mod_cast hle
      by_cases heq : k=l
      · exact Or.inr ⟨heq,Or.inr hy⟩
      · left
        refine ⟨0,by simp,?_⟩
        simpa using comparable_complete_label_translation p g hp hdeg l 0 (k-2)
          (by omega) (by omega) hc hx hz
  · have hcpl := comparable_only_one_incomplete p g hp k l 0 (by omega) hb hx
    have h1 := hcpl 1 (by omega) (by omega)
    have hy := hcpl (k-1) (by omega) (by omega)
    have H := comparable_complete_label_width p g hp hdeg l 1 (k-1) h1 hy
    have hspan : (↑(k-1):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k)]; simp
    rw [hspan,Nat.cast_one,sub_sub] at H
    norm_num at H
    have h0 : 0≤(k:ℝ)-2 := by
        have he : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by omega)
        linarith
    have hm := mul_le_mul_of_nonneg_right hc h0
    have hle : (k:ℝ)≤l+1 := by linarith only [H,hm]
    have hle' : k≤l+1 := by exact_mod_cast hle
    by_cases heq : k=l
    · exact Or.inr ⟨heq,Or.inl hx⟩
    · left
      refine ⟨-1,by simp,?_⟩
      simpa using comparable_complete_label_translation p g hp hdeg l 1 (k-1)
        (by omega) (by omega) hc h1 hy

/-- The actual one-exception budget forces all late marks shared if
an early fibre is incomplete. In the equal-length case slope 1 is
then rigid by the reverse trace. -/
theorem comparable_singlePole_reduction (p g : ℂ[X])
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree)
    (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hc : 1≤(g.leadingCoeff/p.leadingCoeff).re)
    (hreal : (g.leadingCoeff/p.leadingCoeff).im=0)
    (hb : ((comparableIntervalMarks p k \ comparableIntervalMarks g l) ∪
      (comparableIntervalMarks g l \ comparableIntervalMarks p k)).card≤1) :
    (∃ b∈({(0:ℂ),-1}:Finset ℂ),g=p+C b) ∨
      (k=l ∧ 1<(g.leadingCoeff/p.leadingCoeff).re ∧
        comparableIntervalMarks g l⊆comparableIntervalMarks p k ∧
        (¬comparableComplete p g l 0 ∨ ¬comparableComplete p g l (k-1))) := by
  classical
  have hbe : (comparableIntervalMarks p k \ comparableIntervalMarks g l).card≤1 :=
    (Finset.card_le_card Finset.subset_union_left).trans hb
  rcases comparable_singlePole_extreme_reduction p g hp hdeg k l hl hkl hc hbe with h|⟨hkl',hhole⟩
  · exact Or.inl h
  have hx : ∃ a∈comparableIntervalMarks p k, a∉comparableIntervalMarks g l := by
    rcases hhole with h0|h1
    · unfold comparableComplete at h0
      push Not at h0
      obtain ⟨a,ha,hn⟩ := h0
      exact ⟨a,Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr (by omega),ha⟩,hn⟩
    · unfold comparableComplete at h1
      push Not at h1
      obtain ⟨a,ha,hn⟩ := h1
      exact ⟨a,Finset.mem_biUnion.mpr ⟨k-1,Finset.mem_range.mpr (by omega),ha⟩,hn⟩
  obtain ⟨a,ha,han⟩ := hx
  have hlate : comparableIntervalMarks g l⊆comparableIntervalMarks p k := by
    intro b hbm
    by_contra hbn
    have ea := Finset.mem_union_left (comparableIntervalMarks g l \ comparableIntervalMarks p k)
      (Finset.mem_sdiff.mpr ⟨ha,han⟩)
    have eb := Finset.mem_union_right (comparableIntervalMarks p k \ comparableIntervalMarks g l)
      (Finset.mem_sdiff.mpr ⟨hbm,hbn⟩)
    have he := Finset.card_le_one.mp hb a ea b eb
    exact han (he ▸ hbm)
  by_cases hstrict : 1<(g.leadingCoeff/p.leadingCoeff).re
  · exact Or.inr ⟨hkl',hstrict,hlate,hhole⟩
  · have hc1 : (g.leadingCoeff/p.leadingCoeff).re=1 := le_antisymm (le_of_not_gt hstrict) hc
    have hcC : g.leadingCoeff/p.leadingCoeff=1 := Complex.ext (by simpa using hc1) (by simpa using hreal)
    have hplc : p.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at hp; omega)
    have hlc : g.leadingCoeff=p.leadingCoeff := by simpa using (div_eq_iff hplc).mp hcC
    have hrev : 1≤(p.leadingCoeff/g.leadingCoeff).re := by simp [hlc,hplc]
    have hg : 0<g.natDegree := by omega
    have hl0 : comparableComplete g p k 0 := by
      intro b hb
      exact hlate (Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr (by omega),hb⟩)
    have hly : comparableComplete g p k (l-1) := by
      intro b hb
      exact hlate (Finset.mem_biUnion.mpr ⟨l-1,Finset.mem_range.mpr (by omega),hb⟩)
    have h := comparable_complete_label_translation g p hg hdeg.symm k 0 (l-1)
      (by omega) (by omega) hrev hl0 hly
    left
    refine ⟨0,by simp,?_⟩
    simpa using h.symm

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_fibre_eval
#print axioms Conjectures.Erdos.P931.comparable_mark_bounds
#print axioms Conjectures.Erdos.P931.comparable_only_one_incomplete
#print axioms Conjectures.Erdos.P931.comparable_complete_label_width
#print axioms Conjectures.Erdos.P931.comparable_complete_label_translation
#print axioms Conjectures.Erdos.P931.comparable_singlePole_extreme_reduction
#print axioms Conjectures.Erdos.P931.comparable_singlePole_reduction
