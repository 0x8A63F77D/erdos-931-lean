module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleComplete
public import Erdos931.Geometry.Comparable.ComparableDoublePoleEscape

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint ProjectiveTransport TripleProjective

/-- A map whose only projective pole is infinity has denominator one
and a nonconstant numerator in the actual reduced representation. -/
theorem comparableSinglePole_shape (f : RatFunc ℂ)
    (hf : f≠0) (hP : pPoles f={none}) :
    f.denom=1 ∧ 0<f.num.natDegree := by
  have hd : f.denom.natDegree<f.num.natDegree :=
    (infinityMap f ((mem_pPoles f hf none).mp (by rw [hP]; simp))).degree_lt
  have hr : f.denom.roots.toFinset=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨a,ha⟩
    have hm := (some_mem_pPoles_iff f a).mpr ha
    rw [hP] at hm
    simp at hm
  have hs := rootMultiplicity_sum f.denom f.denom.roots.toFinset
    (fun a h=>Multiset.mem_toFinset.mpr h)
  rw [hr,Finset.sum_empty] at hs
  exact ⟨eq_one_of_monic_natDegree_zero f.monic_denom (by omega),by omega⟩

/-- The true negative-label projective marked set is the finite lift
of the positive-label set of the negated numerator. -/
theorem comparableSinglePole_marks (f : RatFunc ℂ) (hf : f≠0)
    (hP : pPoles f={none}) (k : ℕ) :
    pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ))) =
      finiteLift (comparableIntervalMarks (-f.num) k) := by
  classical
  obtain ⟨hd,hn⟩ := comparableSinglePole_shape f hf hP
  have hdeg : f.denom.natDegree<f.num.natDegree := by rw [hd,natDegree_one]; exact hn
  have hfn : ∀ c : ℂ,f≠RatFunc.C c := infinityMap_nonConstant ⟨f,hdeg⟩
  have hp : 0<(-f.num).natDegree := by simpa using hn
  ext P
  rw [mem_pMarks _ hfn]
  cases P with
  | none =>
    constructor
    · rintro ⟨c,_,hc⟩
      have e := affine_polePart (1:ℂ) (-c) one_ne_zero f hfn none
      have eq : affine 1 (-c) f=f-RatFunc.C c := by simp [affine,sub_eq_add_neg]
      rw [eq,polePart,polePart] at e
      have hneg := (mem_pPoles f hf none).mp (by rw [hP]; simp)
      omega
    · intro h
      exact False.elim (none_not_mem_lift _ h)
  | some a =>
    rw [some_mem_lift,comparable_intervalMarks_mem_iff _ hp]
    constructor
    · rintro ⟨c,hc,ho⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
      have he := ((comparableFiniteValue_order f a _ hfn).mp ho).2
      unfold normalizedMapAt at he
      rw [hd,eval_one,div_one] at he
      exact ⟨j,Finset.mem_range.mp hj,by simp [he]⟩
    · rintro ⟨j,hj,he⟩
      refine ⟨-(j:ℂ),Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,?_⟩
      apply (comparableFiniteValue_order f a _ hfn).mpr
      simp only [eval_neg] at he
      have h' : f.num.eval a= -(j:ℂ) := by rw [← he]; simp
      simp [normalizedMapAt,hd,h']

theorem comparableSinglePole_symDiff_card (S T : Finset ℂ) :
    ((finiteLift S\finiteLift T)∪(finiteLift T\finiteLift S)).card=
      ((S\T)∪(T\S)).card := by
  classical
  have he : ((finiteLift S\finiteLift T)∪(finiteLift T\finiteLift S))=
      finiteLift ((S\T)∪(T\S)) := by
    ext P
    cases P <;> simp
  rw [he,finiteLift,Finset.card_map]

/-- Even when the supplied earlier starts are only nonnegative,
the finitely many zero fibres can be excluded by taking later
values larger than their finite sum of absolute values. -/
theorem comparableSinglePole_negativeEscape (f g : RatFunc ℂ) (k : ℕ)
    (hf : f≠0) (hg : g≠0) (hPF : pPoles f={none}) (hPG : pPoles g={none})
    (hesc : comparableOriginalEscape f g k) :
    comparableNegativeOrderedEscape (-f.num) (-g.num) k := by
  classical
  obtain ⟨hfden,hfn⟩ := comparableSinglePole_shape f hf hPF
  obtain ⟨hgden,hgn⟩ := comparableSinglePole_shape g hg hPG
  intro R
  let B : ℝ := ∑ a ∈ f.num.roots.toFinset, ‖g.num.eval a‖
  obtain ⟨z,u,v,hu,huv,hv,_,_,hU,hV⟩ := hesc (max R B)
  unfold normalizedMapAt at hU hV
  rw [hfden,eval_one,div_one] at hU
  rw [hgden,eval_one,div_one] at hV
  have hupos : 0<u := by
    by_contra! hle
    have hzero : u=0 := le_antisymm hle hu
    have hz : f.num.eval z=0 := by simpa [hzero] using hU
    have hnz : f.num≠0 := RatFunc.num_ne_zero hf
    have hm : z∈f.num.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hnz).mpr hz)
    have hbound : ‖g.num.eval z‖≤B :=
      Finset.single_le_sum (fun a _=>norm_nonneg (g.num.eval a)) hm
    rw [hV,Complex.norm_real,Real.norm_eq_abs] at hbound
    have hB : B<v := lt_of_le_of_lt (le_max_right _ _) hv
    exact (not_lt_of_ge ((le_abs_self v).trans hbound)) hB
  exact ⟨z,u,v,hupos,huv,lt_of_le_of_lt (le_max_left _ _) hv,
    by simp [hU],by simp [hV]⟩

/-- Actual one-pole equal-degree comparable-growth contradiction on
original starts and original marked labels. -/
theorem noComparableSinglePole_projective_original (f g : RatFunc ℂ) (k l : ℕ)
    (hf : f≠0) (hg : g≠0) (hl : 3≤l) (hkl : l≤k)
    (hPF : pPoles f={none}) (hPG : pPoles g=pPoles f)
    (hdeg : pDegree f=pDegree g)
    (hb : ((pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ))) \
      pMarks g ((Finset.range l).image (fun j : ℕ=> -(j:ℂ)))) ∪
      (pMarks g ((Finset.range l).image (fun j : ℕ=> -(j:ℂ))) \
      pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ))))).card≤1)
    (hesc : comparableOriginalEscape f g k) : False := by
  obtain ⟨hfden,hfn⟩ := comparableSinglePole_shape f hf hPF
  have hPG' := hPG.trans hPF
  obtain ⟨hgden,hgn⟩ := comparableSinglePole_shape g hg hPG'
  simp only [pDegree,hfden,hgden,natDegree_one] at hdeg
  have hdeg' : g.num.natDegree=f.num.natDegree := by omega
  rw [comparableSinglePole_marks f hf hPF,comparableSinglePole_marks g hg hPG',
      comparableSinglePole_symDiff_card] at hb
  exact noComparableSinglePole_polynomial (-f.num) (-g.num) k l
    (by simpa using hfn) (by simpa using hdeg') hl hkl hb
    (comparableSinglePole_negativeEscape f g k hf hg hPF hPG' hesc)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableSinglePole_shape
#print axioms Conjectures.Erdos.P931.comparableSinglePole_marks
#print axioms Conjectures.Erdos.P931.comparableSinglePole_symDiff_card
#print axioms Conjectures.Erdos.P931.comparableSinglePole_negativeEscape
#print axioms Conjectures.Erdos.P931.noComparableSinglePole_projective_original
