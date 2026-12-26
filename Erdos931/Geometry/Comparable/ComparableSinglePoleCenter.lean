module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleExtremeCase
public import Erdos931.Geometry.Comparable.ComparableSinglePoleLogDerivative

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

/-- Step-two centered grid; multiplication by two avoids fractional labels. -/
@[expose] def comparableCenterGrid (k : ℕ) : Finset ℂ :=
  (Finset.range k).image (fun j : ℕ=>(2:ℂ)*j-((k-1:ℕ):ℂ))

@[expose] def comparableCenterPolynomial (p : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C 2*p-C ((k-1:ℕ):ℂ)

theorem comparableCenterGrid_card (k : ℕ) :
    (comparableCenterGrid k).card=k := by
  unfold comparableCenterGrid
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    apply Nat.cast_injective (R:=ℂ)
    linear_combination h/2),Finset.card_range]

theorem comparableCenterPolynomial_degree (p : ℂ[X]) (k : ℕ) :
    (comparableCenterPolynomial p k).natDegree=p.natDegree := by
  unfold comparableCenterPolynomial
  rw [natDegree_sub_C,natDegree_C_mul (by norm_num : (2:ℂ)≠0)]

theorem comparableCenterPolynomial_leadingCoeff (p : ℂ[X]) (hp : 0<p.natDegree) (k : ℕ) :
    (comparableCenterPolynomial p k).leadingCoeff=2*p.leadingCoeff := by
  unfold comparableCenterPolynomial
  rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_mul,leadingCoeff_C]
  apply lt_of_le_of_lt degree_C_le
  exact natDegree_pos_iff_degree_pos.mp (by
    rw [natDegree_C_mul (by norm_num : (2:ℂ)≠0)]; exact hp)

theorem comparable_intervalMarks_mem_iff (p : ℂ[X]) (hp : 0<p.natDegree) (k : ℕ) (a : ℂ) :
    a∈comparableIntervalMarks p k ↔ ∃ j<k,p.eval a=(j:ℂ) := by
  unfold comparableIntervalMarks
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,ha⟩
    exact ⟨j,Finset.mem_range.mp hj,comparable_fibre_eval p hp _ _ ha⟩
  · rintro ⟨j,hj,he⟩
    have hn : p-C (j:ℂ)≠0 := by
      intro h
      have hd := congrArg natDegree h
      rw [natDegree_sub_C,natDegree_zero] at hd
      omega
    exact ⟨j,Finset.mem_range.mpr hj,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr
      (by simp [IsRoot,he]))⟩

/-- Centering preserves the exact geometric marked set, not only its
cardinality. Bridges the interval trace and logarithmic derivative lanes. -/
theorem comparable_center_marks (p : ℂ[X]) (hp : 0<p.natDegree) (k : ℕ) (hk : 0<k) :
    comparableMarks (comparableCenterGrid k) (comparableCenterPolynomial p k)=comparableIntervalMarks p k := by
  ext a
  rw [comparableMarks_mem_iff _ _ (by rwa [comparableCenterPolynomial_degree])
    (by rwa [comparableCenterGrid_card]),comparable_intervalMarks_mem_iff p hp k]
  unfold comparableCenterGrid comparableCenterPolynomial
  simp only [Finset.mem_image,Finset.mem_range,eval_sub,eval_mul,eval_C]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨j,hj,by linear_combination -he/2⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨j,hj,by rw [he]⟩

/-- If an early extreme is incomplete and there is only one exclusive
point total, the centered late marks are the exact erase of the early
marks, as demanded by the logarithmic derivative proof. -/
theorem comparable_center_unique_exclusive (p g : ℂ[X])
    (hp : 0<p.natDegree) (hg : 0<g.natDegree) (k : ℕ) (hk : 0<k)
    (hsub : comparableIntervalMarks g k⊆comparableIntervalMarks p k)
    (hb : (comparableIntervalMarks p k \ comparableIntervalMarks g k).card≤1)
    (hhole : ¬comparableComplete p g k 0 ∨ ¬comparableComplete p g k (k-1)) :
    ∃ a∈comparableMarks (comparableCenterGrid k) (comparableCenterPolynomial p k),
      comparableMarks (comparableCenterGrid k) (comparableCenterPolynomial g k)=
        (comparableMarks (comparableCenterGrid k) (comparableCenterPolynomial p k)).erase a := by
  classical
  rw [comparable_center_marks p hp k hk,comparable_center_marks g hg k hk]
  have hx : ∃ a∈comparableIntervalMarks p k,a∉comparableIntervalMarks g k := by
    rcases hhole with hh|hh
    · unfold comparableComplete at hh
      push Not at hh
      obtain ⟨a,ha,hn⟩ := hh
      exact ⟨a,Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr hk,ha⟩,hn⟩
    · unfold comparableComplete at hh
      push Not at hh
      obtain ⟨a,ha,hn⟩ := hh
      exact ⟨a,Finset.mem_biUnion.mpr ⟨k-1,Finset.mem_range.mpr (by omega),ha⟩,hn⟩
  obtain ⟨a,ha,hn⟩ := hx
  refine ⟨a,ha,?_⟩
  ext b
  rw [Finset.mem_erase]
  constructor
  · intro h
    exact ⟨fun he=>hn (he ▸ h),hsub h⟩
  · rintro ⟨hne,hm⟩
    by_contra h
    exact hne (Finset.card_le_one.mp hb b (Finset.mem_sdiff.mpr ⟨hm,h⟩)
      a (Finset.mem_sdiff.mpr ⟨ha,hn⟩))

/-- The uncentered interval wrapper and generic mark polynomial use
the same actual points. -/
theorem comparable_uncentered_marks (p : ℂ[X]) (hp : 0<p.natDegree) (k : ℕ) (hk : 0<k) :
    comparableMarks ((Finset.range k).image (fun j : ℕ=>(j:ℂ))) p=comparableIntervalMarks p k := by
  ext a
  rw [comparableMarks_mem_iff _ _ hp (by
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]; exact hk),
    comparable_intervalMarks_mem_iff p hp k]
  simp only [Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j,hj,h.symm⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨j,hj,h.symm⟩

theorem comparable_uncentered_unique_exclusive (p g : ℂ[X])
    (hp : 0<p.natDegree) (hg : 0<g.natDegree) (k : ℕ) (hk : 0<k)
    (hsub : comparableIntervalMarks g k⊆comparableIntervalMarks p k)
    (hb : (comparableIntervalMarks p k \ comparableIntervalMarks g k).card≤1)
    (hhole : ¬comparableComplete p g k 0 ∨ ¬comparableComplete p g k (k-1)) :
    let I := (Finset.range k).image (fun j : ℕ=>(j:ℂ))
    ∃ a∈comparableMarks I p,comparableMarks I g=(comparableMarks I p).erase a := by
  intro I
  obtain ⟨a,ha,h⟩ := comparable_center_unique_exclusive p g hp hg k hk hsub hb hhole
  rw [comparable_center_marks p hp k hk] at ha
  rw [comparable_center_marks g hg k hk,comparable_center_marks p hp k hk] at h
  rw [comparable_uncentered_marks p hp k hk,comparable_uncentered_marks g hg k hk]
  exact ⟨a,ha,h⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableCenterGrid_card
#print axioms Conjectures.Erdos.P931.comparableCenterPolynomial_degree
#print axioms Conjectures.Erdos.P931.comparableCenterPolynomial_leadingCoeff
#print axioms Conjectures.Erdos.P931.comparable_intervalMarks_mem_iff
#print axioms Conjectures.Erdos.P931.comparable_center_marks
#print axioms Conjectures.Erdos.P931.comparable_center_unique_exclusive
#print axioms Conjectures.Erdos.P931.comparable_uncentered_marks
#print axioms Conjectures.Erdos.P931.comparable_uncentered_unique_exclusive
