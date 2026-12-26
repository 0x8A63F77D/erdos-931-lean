module
public import Conjectures.Erdos.P931.FourThreeXSum

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree

variable {K : Type*} [Field K] {n : ℕ}
open Finset

/-- A literal coefficient of the actual shifted monomial, without a
computationally generated matrix or a restriction on the labels/weights. -/
def rawTaylorEntry (i j z h : K) (a : Col n) (l : Index) : K :=
  if l.r ≤ a.u ∧ l.d ≤ a.v ∧ l.f ≤ a.t ∧ a.t-l.f ≤ l.c ∧ l.c ≤ a.s+a.t-l.f then
    bin a.u l.r i * bin a.v l.d j * bin a.s (l.c-(a.t-l.f)) z * bin a.t l.f h
  else 0

theorem rawTaylorEntry_eq (i j z h : K) (a : Col n) (l : Index) :
    (∑ p ∈ indices a with key a p = l, value i j z h a p) =
      rawTaylorEntry i j z h a l := by
  rcases l with ⟨r,d,c,f⟩
  let p : ℕ × ℕ × ℕ × ℕ := (r,d,f,c-(a.t-f))
  let ok : Prop := r ≤ a.u ∧ d ≤ a.v ∧ f ≤ a.t ∧ a.t-f ≤ c ∧ c ≤ a.s+a.t-f
  have hm (q : ℕ × ℕ × ℕ × ℕ) :
      q ∈ ((indices a).filter fun q => key a q = ⟨r,d,c,f⟩) ↔ q = p ∧ ok := by
    rcases q with ⟨r',d',f',e'⟩
    simp only [mem_filter, indices, mem_product, mem_range, key, Index.mk.injEq,
      p, Prod.mk.injEq, ok]
    constructor <;> intro hq <;> omega
  by_cases hh : ok
  · have eq : ((indices a).filter fun q => key a q = ⟨r,d,c,f⟩) = {p} := by
      ext q
      rw [hm q]
      simp [hh]
    rw [eq, sum_singleton]
    simp only [rawTaylorEntry, ite_eq_left (show r ≤ a.u ∧ d ≤ a.v ∧ f ≤ a.t ∧
      a.t-f ≤ c ∧ c ≤ a.s+a.t-f from hh), p, value]
  · have eq : ((indices a).filter fun q => key a q = ⟨r,d,c,f⟩) = ∅ := by
      ext q
      rw [hm q]
      simp [hh]
    rw [eq, sum_empty]
    rw [rawTaylorEntry, ite_eq_right (show ¬(r ≤ a.u ∧ d ≤ a.v ∧ f ≤ a.t ∧
      a.t-f ≤ c ∧ c ≤ a.s+a.t-f) from hh)]

theorem taylor_eq_rawEntries {ι : Type*} (s : Finset ι) (w : ι → K)
    (col : ι → Col n) (i j z h : K) (l : Index) :
    taylor s w col i j z h l = ∑ u ∈ s, w u * rawTaylorEntry i j z h (col u) l := by
  unfold taylor
  apply sum_congr rfl
  intro a _
  rw [rawTaylorEntry_eq]

#print axioms rawTaylorEntry_eq
#print axioms taylor_eq_rawEntries
end Conjectures.Erdos.P931.FourThree
