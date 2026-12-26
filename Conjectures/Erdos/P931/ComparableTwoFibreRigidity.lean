module
public import Conjectures.Erdos.P931.LowerEndpointDiscriminantBudget
public import Conjectures.Erdos.P931.ParameterLine

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]

/-- Two distinct complete fibres of a nonconstant polynomial contain
strictly more distinct points than its degree. This keeps the actual
derivative ramification rather than assuming simple roots. -/
theorem polynomial_two_fibres_card_gt (p : K[X]) (hp : 0<p.natDegree)
    (x y : K) (hxy : x≠y) :
    p.natDegree < ((p-C x).roots.toFinset ∪ (p-C y).roots.toFinset).card := by
  have hne (v : K) : p-C v≠0 := by
    intro h
    have hd : (p-C v).natDegree=p.natDegree := natDegree_sub_C
    rw [h,natDegree_zero] at hd
    omega
  have hdis : Disjoint (p-C x).roots.toFinset (p-C y).roots.toFinset := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have e := (mem_roots (hne x)).mp (Multiset.mem_toFinset.mp ha)
    have d := (mem_roots (hne y)).mp (Multiset.mem_toFinset.mp hb)
    have ex : p.eval a=x := by simpa [IsRoot,sub_eq_zero] using e
    have ey : p.eval a=y := by simpa [IsRoot,sub_eq_zero] using d
    exact hxy (ex.symm.trans ey)
  have h1 := polynomialFiber_ramification p x hp.ne'
  have h2 := polynomialFiber_ramification p y hp.ne'
  have hsum := finite_rootMultiplicity_sum_le_degree p.derivative
    ((p-C x).roots.toFinset ∪ (p-C y).roots.toFinset)
  rw [Finset.sum_union hdis,natDegree_derivative] at hsum
  rw [Finset.card_union_of_disjoint hdis]
  omega

/-- Equality on two complete distinct fibres enforces a genuine
polynomial identity whenever the comparison polynomial has degree
at most that of the fibre map. -/
theorem polynomial_two_fibres_rigid (p q : K[X]) (hp : 0<p.natDegree)
    (hq : q.natDegree≤p.natDegree) (x y : K) (hxy : x≠y)
    (hvan : ∀ a∈(p-C x).roots.toFinset ∪ (p-C y).roots.toFinset,q.eval a=0) :
    q=0 := by
  by_contra hne
  have hsub : (p-C x).roots.toFinset ∪ (p-C y).roots.toFinset ⊆ q.roots.toFinset := by
    intro a ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hvan a ha))
  have hc := polynomial_two_fibres_card_gt p hp x y hxy
  have hd := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
  omega

/-- Actual equal-degree map saturation on two extreme fibres.
No primitive parameter assumption is required. -/
theorem equal_degree_two_fibre_affine (p g : K[X])
    (hp : 0<p.natDegree) (hg : g.natDegree≤p.natDegree)
    (x y b : K) (hxy : x≠y)
    (hx : ∀ a∈(p-C x).roots, g.eval a=x+b)
    (hy : ∀ a∈(p-C y).roots, g.eval a=y+b) :
    g=p+C b := by
  let q := g-(p+C b)
  have hq : q.natDegree≤p.natDegree := by
    dsimp [q]
    exact (natDegree_sub_le _ _).trans (max_le hg (by rw [natDegree_add_C]))
  have hne (v : K) : p-C v≠0 := by
    intro h
    have hd : (p-C v).natDegree=p.natDegree := natDegree_sub_C
    rw [h,natDegree_zero] at hd
    omega
  have hvan : ∀ a∈(p-C x).roots.toFinset ∪ (p-C y).roots.toFinset,q.eval a=0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · have h := Multiset.mem_toFinset.mp ha
      have e := (mem_roots (hne x)).mp h
      have ex : p.eval a=x := by simpa [IsRoot,sub_eq_zero] using e
      simp [q,ex,hx a h]
    · have h := Multiset.mem_toFinset.mp ha
      have e := (mem_roots (hne y)).mp h
      have ey : p.eval a=y := by simpa [IsRoot,sub_eq_zero] using e
      simp [q,ey,hy a h]
  exact sub_eq_zero.mp (polynomial_two_fibres_rigid p q hp hq x y hxy hvan)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.polynomial_two_fibres_card_gt
#print axioms Conjectures.Erdos.P931.polynomial_two_fibres_rigid
#print axioms Conjectures.Erdos.P931.equal_degree_two_fibre_affine
