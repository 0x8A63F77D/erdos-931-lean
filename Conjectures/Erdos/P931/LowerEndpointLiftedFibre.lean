module
public import Conjectures.Erdos.P931.LowerEndpointFormalBranches

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Every point of a wholly simple finite fibre has a formal branch, and
these branches exhaust the full degree-D lifted polynomial. -/
theorem lifted_simple_fibre_complete (g : K[X]) (y : K)
    (hg : 0<g.natDegree)
    (hsimple : ∀ a∈(g-C y).roots,rootMultiplicity a (g-C y)=1) :
    let s := (g-C y).roots.toFinset
    let p := g.map PowerSeries.C-C (PowerSeries.C y+PowerSeries.X)
    ∃ lift : K→PowerSeries K,
      (∀ a∈s,PowerSeries.constantCoeff (lift a)=a) ∧
      (∀ a∈s,p.IsRoot (lift a)) ∧
      p.roots=s.val.map lift ∧ p.Splits := by
  classical
  intro s p
  have hdeg : (g-C y).natDegree=g.natDegree := natDegree_sub_C
  have hrootne : g-C y≠0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    omega
  have hex (a : K) (ha : a∈s) : ∃ α : PowerSeries K,
      PowerSeries.constantCoeff α=a ∧ p.IsRoot α := by
    have ha' : a∈(g-C y).roots := Multiset.mem_toFinset.mp ha
    have hroot := (mem_roots hrootne).mp ha'
    have hv : g.eval a=y := by simpa [IsRoot,sub_eq_zero] using hroot
    have hder : g.derivative.eval a≠0 := by
      intro hd
      have hr : (g-C y).derivative.IsRoot a := by simp [IsRoot,hd]
      have htwo := (one_lt_rootMultiplicity_iff_isRoot hrootne).mpr ⟨hroot,hr⟩
      rw [hsimple a ha'] at htwo
      omega
    obtain ⟨α,hα,hga⟩ := simple_fibre_root_lifts g y a hg hv hder
    exact ⟨α,hα,by simpa [p,IsRoot,sub_eq_zero] using hga⟩
  let lift : K→PowerSeries K := fun a => if ha : a∈s then Classical.choose (hex a ha) else 0
  have hlift (a : K) (ha : a∈s) : PowerSeries.constantCoeff (lift a)=a ∧ p.IsRoot (lift a) := by
    simpa only [lift,dite_eq_left ha] using Classical.choose_spec (hex a ha)
  have hpdeg : p.natDegree=g.natDegree := by
    simp only [p,natDegree_sub_C,natDegree_map_eq_of_injective PowerSeries.C_injective]
  have hpne : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hpdeg
    omega
  have hsNodup : (g-C y).roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    by_cases ha : a∈(g-C y).roots
    · rw [count_roots,hsimple a ha]
    · rw [Multiset.count_eq_zero.mpr ha]
      omega
  have hscard : s.card=g.natDegree := by
    dsimp only [s]
    rw [Multiset.toFinset_card_of_nodup hsNodup,IsAlgClosed.card_roots_eq_natDegree,hdeg]
  have hmnodup : (s.val.map lift).Nodup := by
    have hS : s.val.Nodup := s.nodup
    refine Multiset.Nodup.map_on ?_ hS
    intro a ha b hb he
    have hh := congrArg PowerSeries.constantCoeff he
    rwa [(hlift a ha).1,(hlift b hb).1] at hh
  have hle : s.val.map lift≤p.roots := by
    apply Multiset.le_iff_count.mpr
    intro α
    by_cases hα : α∈s.val.map lift
    · obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hα
      have hr := (mem_roots hpne).mpr (hlift a ha).2
      have hpCount := Multiset.count_pos.mpr hr
      have hlCount := Multiset.nodup_iff_count_le_one.mp hmnodup (lift a)
      omega
    · rw [Multiset.count_eq_zero.mpr hα]
      omega
  have hmcard : (s.val.map lift).card=g.natDegree := by
    rw [Multiset.card_map]
    exact hscard
  have hEq : s.val.map lift=p.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hmcard,← hpdeg]; exact card_roots' _)
  refine ⟨lift,fun a ha=>(hlift a ha).1,fun a ha=>(hlift a ha).2,hEq.symm,?_⟩
  exact splits_iff_card_roots.mpr (by rw [← hEq,hmcard,hpdeg])

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.lifted_simple_fibre_complete
