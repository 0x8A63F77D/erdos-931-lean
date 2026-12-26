module
public import Conjectures.Erdos.P931.UpperEndpointRealTransport

/-! A genuine real rational map has conjugation-stable poles and
marked preimages at real labels. Consequently, after a real pole
is sent to infinity, the only possible other special point is real
and can be moved to zero by a real translation. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial ProjectiveTransport
noncomputable section

def conjPoint : Point ℂ → Point ℂ
  | none => none
  | some a => some (Complex.conjAe a)

theorem conjPoint_involutive : Function.Involutive conjPoint := by
  intro P
  cases P <;> simp [conjPoint]

theorem conjPoly_eval (p : ℂ[X]) (a : ℂ) :
    (conjPoly p).eval (Complex.conjAe a)=Complex.conjAe (p.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,eval_add,hp,hq]
  | monomial n c => simp [conjPoly,Polynomial.map_monomial,eval_monomial,map_mul,map_pow]

theorem conjRoots_mem (p : ℂ[X]) (hp : p≠0) (hfix : conjPoly p=p)
    (a : ℂ) (ha : a∈p.roots) : Complex.conjAe a∈p.roots := by
  rw [mem_roots hp] at ha ⊢
  change p.eval a=0 at ha
  change p.eval (Complex.conjAe a)=0
  rw [← hfix,conjPoly_eval,ha,map_zero]

theorem some_mem_pPoles_iff (f : RatFunc ℂ) (a : ℂ) :
    some a∈pPoles f ↔ a∈f.denom.roots.toFinset := by
  unfold pPoles
  split <;> simp

theorem some_mem_pZeros_iff (f : RatFunc ℂ) (a : ℂ) :
    some a∈pZeros f ↔ a∈f.num.roots.toFinset := by
  unfold pZeros
  split <;> simp

theorem conjPoles_stable (f : RatFunc ℂ) (hf : conjRat f=f)
    (P : Point ℂ) (hP : P∈pPoles f) : conjPoint P∈pPoles f := by
  cases P with
  | none => exact hP
  | some a =>
    rw [some_mem_pPoles_iff] at hP
    change some (Complex.conjAe a)∈pPoles f
    rw [some_mem_pPoles_iff]
    exact Multiset.mem_toFinset.mpr (conjRoots_mem f.denom f.denom_ne_zero
      (conjFixed_reduced f hf).2 a (Multiset.mem_toFinset.mp hP))

theorem conjZeros_stable (f : RatFunc ℂ) (hf : conjRat f=f) (hf0 : f≠0)
    (P : Point ℂ) (hP : P∈pZeros f) : conjPoint P∈pZeros f := by
  cases P with
  | none => exact hP
  | some a =>
    rw [some_mem_pZeros_iff] at hP
    change some (Complex.conjAe a)∈pZeros f
    rw [some_mem_pZeros_iff]
    exact Multiset.mem_toFinset.mpr (conjRoots_mem f.num (RatFunc.num_ne_zero hf0)
      (conjFixed_reduced f hf).1 a (Multiset.mem_toFinset.mp hP))

theorem conjMarks_stable (f : RatFunc ℂ) (hf : conjRat f=f)
    (hn : ∀ c : ℂ,f≠RatFunc.C c) (S : Finset ℂ) (hS : ∀ c∈S,c.im=0)
    (P : Point ℂ) (hP : P∈pMarks f S) : conjPoint P∈pMarks f S := by
  obtain ⟨c,hc,hq⟩ := Finset.mem_biUnion.mp hP
  have hcfix : conjRat (f-RatFunc.C c)=f-RatFunc.C c := by
    rw [map_sub,hf,conjRat_C,(conjAe_fixed_iff c).mpr (hS c hc)]
  exact Finset.mem_biUnion.mpr ⟨c,hc,conjZeros_stable _ hcfix (sub_ne_zero.mpr (hn c)) P hq⟩

theorem mem_conj_iff (S : Finset (Point ℂ))
    (h : ∀ P∈S,conjPoint P∈S) (P : Point ℂ) : conjPoint P∈S ↔ P∈S := by
  constructor
  · intro hp
    have hh := h _ hp
    rwa [conjPoint_involutive P] at hh
  · exact h P

def upperExclusive (F G : RatFunc ℂ) (S T : Finset ℂ) : Finset (Point ℂ) :=
  (pMarks F S \ pMarks G T)∪(pMarks G T \ pMarks F S)

def upperSpecial (F G : RatFunc ℂ) (S T : Finset ℂ) : Finset (Point ℂ) :=
  pPoles F∪upperExclusive F G S T

theorem upperSpecial_stable (f g : RatFunc ℂ) (hf : conjRat f=f) (hg : conjRat g=g)
    (hnf : ∀ c : ℂ,f≠RatFunc.C c) (hng : ∀ c : ℂ,g≠RatFunc.C c)
    (S T : Finset ℂ) (hS : ∀ c∈S,c.im=0) (hT : ∀ c∈T,c.im=0)
    (P : Point ℂ) (hP : P∈upperSpecial f g S T) : conjPoint P∈upperSpecial f g S T := by
  unfold upperSpecial upperExclusive at hP ⊢
  simpa only [Finset.mem_union,Finset.mem_sdiff,
    mem_conj_iff (pPoles f) (conjPoles_stable f hf) P,
    mem_conj_iff (pMarks f S) (conjMarks_stable f hf hnf S hS) P,
    mem_conj_iff (pMarks g T) (conjMarks_stable g hg hng T hT) P] using hP

theorem selectRealSecond (U : Finset (Point ℂ)) (hi : none∈U) (hc : U.card≤2)
    (hstable : ∀ P∈U,conjPoint P∈U) :
    ∃ t : ℂ,t.im=0 ∧ U⊆{none,some t} := by
  by_cases ht : ∃ t : ℂ,some t∈U
  · obtain ⟨t,ht⟩ := ht
    have hsub : ({none,some t}:Finset (Point ℂ))⊆U := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact hi
      · exact ht
    have he := Finset.eq_of_subset_of_card_le hsub (show U.card≤({none,some t}:Finset (Point ℂ)).card by
      simpa using hc)
    have hconj : some (Complex.conjAe t)∈({none,some t}:Finset (Point ℂ)) :=
      he.symm ▸ hstable (some t) ht
    have hf : Complex.conjAe t=t := by simpa using hconj
    exact ⟨t,(conjAe_fixed_iff t).mp hf,fun _ hp=>he.symm ▸ hp⟩
  · refine ⟨0,by simp,?_⟩
    intro p hp
    cases p with
    | none => simp
    | some a => exact False.elim (ht ⟨a,hp⟩)

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperSpecial_stable
#print axioms Conjectures.Erdos.P931.UpperEndpoint.selectRealSecond
