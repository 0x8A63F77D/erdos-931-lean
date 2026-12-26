module
public import Conjectures.Erdos.P931.UpperEndpointGeometry
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Global capacity of actual upper-endpoint fibres

Disjointness is proved for the actual early root sets; on the other
side the multiplicity capacity is the true total degree. Summing the
point tangent bound through these same sets produces the global U2
bound, with no declaration about hypothetical fibre tables.
-/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

def markedFibre (F : RatFunc ℂ) (i : ℕ) : Finset ℂ :=
  (F.num-C (i:ℂ)*F.denom).roots.toFinset

def markedMultiplicity (F : RatFunc ℂ) (i : ℕ) (a : ℂ) : ℕ :=
  rootMultiplicity a (F.num-C (i:ℂ)*F.denom)

def markedMoment (F : RatFunc ℂ) (n r : ℕ) (c : ℂ) (i : ℕ) : ℝ :=
  ∑ a∈markedFibre F i, ((endpointNormalizedW r (n+1) c F a)^2).re

def lateCharge (G : RatFunc ℂ) (r j : ℕ) (a : ℂ) : ℝ :=
  if a∈markedFibre G j then
    (markedMultiplicity G j a:ℝ)*(Nat.choose r j:ℝ) else 0

theorem markedMultiplicity_sumReal
    (F : RatFunc ℂ) (i : ℕ)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) :
    (∑ a∈markedFibre F i,(markedMultiplicity F i a:ℝ))=(F.num.natDegree:ℝ) := by
  have hp : F.num-C (i:ℂ)*F.denom=
      fibrePolynomial F.num F.denom.natDegree (i:ℂ) := by
    unfold fibrePolynomial
    conv_lhs => rw [ratFunc_denom_eq_X_pow F hroots]
  have hh := fibreMultiplicity_sum F.num F.denom.natDegree hF (i:ℂ)
  have hh' := congrArg Complex.reAddGroupHom hh
  simp only [map_sum,Complex.coe_reAddGroupHom,Complex.natCast_re] at hh'
  simpa only [markedFibre,markedMultiplicity,hp] using hh'

theorem markedFibre_disjoint
    (F : RatFunc ℂ) (n : ℕ)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hnzero : ∀ i≤n, ∀ a∈markedFibre F i,a≠0) :
    Set.PairwiseDisjoint (↑(Finset.range (n+1)) : Set ℕ) (markedFibre F) := by
  classical
  intro i hi j _ hij
  change Disjoint (markedFibre F i) (markedFibre F j)
  rw [Finset.disjoint_left]
  intro a ha hb
  have hi' : i≤n := by have := Finset.mem_range.mp (show i∈Finset.range (n+1) from hi); omega
  have hane := hnzero i hi' a ha
  have hd := ratFunc_denom_eq_X_pow F hroots
  have hra : a∈(fibrePolynomial F.num F.denom.natDegree (i:ℂ)).roots := by
    have h := Multiset.mem_toFinset.mp ha
    change a∈(F.num-C (i:ℂ)*F.denom).roots at h
    rw [hd,← fibrePolynomial] at h
    exact h
  have hrb : a∈(fibrePolynomial F.num F.denom.natDegree (j:ℂ)).roots := by
    have h := Multiset.mem_toFinset.mp hb
    change a∈(F.num-C (j:ℂ)*F.denom).roots at h
    rw [hd,← fibrePolynomial] at h
    exact h
  exact hij (Nat.cast_injective (fibreLabel_unique F.num F.denom.natDegree hF a
    (i:ℂ) (j:ℂ) (pow_ne_zero _ hane) hra hrb))

theorem markedFibre_cardReal (F : RatFunc ℂ) (i : ℕ)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hsimple : ∀ a∈markedFibre F i,markedMultiplicity F i a=1) :
    ((markedFibre F i).card:ℝ)=(F.num.natDegree:ℝ) := by
  calc
    _ = ∑ a∈markedFibre F i,(1:ℝ) := by simp
    _ = ∑ a∈markedFibre F i,(markedMultiplicity F i a:ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [hsimple a ha,Nat.cast_one]
    _ = _ := markedMultiplicity_sumReal F i hroots hF

theorem realChooseSum (n : ℕ) :
    (∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ))=2^n := by
  exact_mod_cast Nat.sum_range_choose n

theorem lateCharge_nonneg (G : RatFunc ℂ) (r j : ℕ) (a : ℂ) :
    0≤lateCharge G r j a := by
  unfold lateCharge
  split_ifs
  · positivity
  · exact le_rfl

/-- The bound is valid for any set of distinct parameter points,
not just one early fibre. It uses the entire true late multiplicity
sum exactly once. -/
theorem lateCharge_capacity (G : RatFunc ℂ) (r j : ℕ) (U : Finset ℂ)
    (hroots : ∀ a∈G.denom.roots,a=0)
    (hG : G.denom.natDegree<G.num.natDegree) :
    (∑ a∈U,lateCharge G r j a) ≤ (G.num.natDegree:ℝ)*(Nat.choose r j:ℝ) := by
  classical
  unfold lateCharge
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ a∈markedFibre G j,(markedMultiplicity G j a:ℝ)*(Nat.choose r j:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro a _ _
        positivity
    _ = _ := by rw [← Finset.sum_mul,markedMultiplicity_sumReal G j hroots hG]

/-- U2 capacity from actual shared roots and the point tangent
inequality. The hypotheses of this auxiliary theorem are supplied by
actualUpperTraceGeometry, with precisely the same c. -/
theorem upperWeightedCapacity_fromGeometry
    (F G : RatFunc ℂ) (n r : ℕ) (c : ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hEarly : ∀ i≤n, ∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤r,a∈markedFibre G j)
    (hpoint : ∀ i≤n, ∀ j≤r, ∀ a∈markedFibre F i, a∈markedFibre G j →
      (Nat.choose n i:ℝ)*(3-((endpointNormalizedW r (n+1) c F a)^2).re)/2 ≤
        (markedMultiplicity G j a:ℝ)*(Nat.choose r j:ℝ)) :
    (∑ i∈Finset.range (n+1),
      (Nat.choose n i:ℝ)*(3*(F.num.natDegree:ℝ)-markedMoment F n r c i)/2) ≤
      (G.num.natDegree:ℝ)*2^r := by
  classical
  let U := (Finset.range (n+1)).biUnion (markedFibre F)
  have hdisj := markedFibre_disjoint F n hFroots hF
    (fun i hi a ha => (hEarly i hi a ha).1)
  have hrow (i : ℕ) (hi : i≤n) :
      (Nat.choose n i:ℝ)*(3*(F.num.natDegree:ℝ)-markedMoment F n r c i)/2 =
        ∑ a∈markedFibre F i,
          (Nat.choose n i:ℝ)*(3-((endpointNormalizedW r (n+1) c F a)^2).re)/2 := by
    have hcard := markedFibre_cardReal F i hFroots hF
      (fun a ha => (hEarly i hi a ha).2.1)
    calc
      _ = ((Nat.choose n i:ℝ)/2)*
          (∑ a∈markedFibre F i,(3-((endpointNormalizedW r (n+1) c F a)^2).re)) := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcard]
        unfold markedMoment
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
  calc
    _ ≤ ∑ i∈Finset.range (n+1), ∑ a∈markedFibre F i,
        ∑ j∈Finset.range (r+1),lateCharge G r j a := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤n := by have := Finset.mem_range.mp hi; omega
      rw [hrow i hi']
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨_,_,j,hj,hja⟩ := hEarly i hi' a ha
      have hh := hpoint i hi' j hj a ha hja
      have hj' : j∈Finset.range (r+1) := Finset.mem_range.mpr (by omega)
      have hterm : lateCharge G r j a ≤
          ∑ j∈Finset.range (r+1),lateCharge G r j a :=
        Finset.single_le_sum (fun k _ => lateCharge_nonneg G r k a) hj'
      exact hh.trans (by simpa only [lateCharge,ite_eq_left hja] using hterm)
    _ = ∑ a∈U, ∑ j∈Finset.range (r+1),lateCharge G r j a :=
      (Finset.sum_biUnion hdisj).symm
    _ = ∑ j∈Finset.range (r+1), ∑ a∈U,lateCharge G r j a := Finset.sum_comm
    _ ≤ ∑ j∈Finset.range (r+1),(G.num.natDegree:ℝ)*(Nat.choose r j:ℝ) :=
      Finset.sum_le_sum (fun j _ => lateCharge_capacity G r j U hGroots hG)
    _ = _ := by rw [← Finset.mul_sum,realChooseSum]

/-- The actual trace of each marked early fibre is its unweighted
moment because every one of these actual roots is simple. -/
theorem markedMoment_eq_realTrace
    (F : RatFunc ℂ) (n r : ℕ) (c : ℂ) (i : ℕ)
    (hsimple : ∀ a∈markedFibre F i,markedMultiplicity F i a=1) :
    markedMoment F n r c i =
      (∑ a∈markedFibre F i,
        (markedMultiplicity F i a:ℂ)*(endpointNormalizedW r (n+1) c F a)^2).re := by
  have hh : (∑ a∈markedFibre F i,
      (markedMultiplicity F i a:ℂ)*(endpointNormalizedW r (n+1) c F a)^2) =
      ∑ a∈markedFibre F i,(endpointNormalizedW r (n+1) c F a)^2 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hsimple a ha]
    simp
  rw [hh]
  change _=Complex.reAddGroupHom _
  simp only [map_sum,Complex.coe_reAddGroupHom,markedMoment]

/-- Actual positive quadratic moments and the global capacity,
both using the same endpoint constant obtained from the actual
rational identity. -/
theorem actualUpperCapacity
    (F G : RatFunc ℂ) (n r : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (r+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots)
    (hend : (r+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    ∃ c : ℂ, c≠0 ∧ c.im=0 ∧
      (∀ i≤n, ∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
        ∃ j≤r,a∈markedFibre G j) ∧
      (∀ i≤n, ∀ j≤r, ∀ a∈markedFibre F i, a∈markedFibre G j →
        ((endpointNormalizedW r (n+1) c F a)^2).re =
          (Nat.choose n i:ℝ)^2/((markedMultiplicity G j a:ℝ)^2*(Nat.choose r j:ℝ)^2)) ∧
      (∑ i∈Finset.range (n+1),
        (Nat.choose n i:ℝ)*(3*(F.num.natDegree:ℝ)-markedMoment F n r c i)/2) ≤
        (G.num.natDegree:ℝ)*2^r ∧
      ∃ A B C₀ : ℝ, 0<A ∧ ∀ i≤n,
        markedMoment F n r c i=A*(i:ℝ)^2+B*(i:ℝ)+C₀ := by
  obtain ⟨c,hc,hreal,hpoint,hEarly,A,B,C₀,hA,hTrace⟩ :=
    actualUpperTraceGeometry F G n r hFroots hGroots hF hG hmode hFreal hGreal hshare hend
  have hE : ∀ i≤n, ∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤r,a∈markedFibre G j := by
    simp only [markedFibre,Multiset.mem_toFinset,markedMultiplicity]
    exact hEarly
  have hP : ∀ i≤n, ∀ j≤r, ∀ a∈markedFibre F i, a∈markedFibre G j →
      ((endpointNormalizedW r (n+1) c F a)^2).re =
        (Nat.choose n i:ℝ)^2/((markedMultiplicity G j a:ℝ)^2*(Nat.choose r j:ℝ)^2) ∧
      (Nat.choose n i:ℝ)*(3-((endpointNormalizedW r (n+1) c F a)^2).re)/2 ≤
        (markedMultiplicity G j a:ℝ)*(Nat.choose r j:ℝ) := by
    simp only [markedFibre,Multiset.mem_toFinset,markedMultiplicity]
    intro i hi j hj a ha hb
    exact hpoint i j hi hj a ha hb
  refine ⟨c,hc,hreal,hE,(fun i hi j hj a ha hb => (hP i hi j hj a ha hb).1),
    upperWeightedCapacity_fromGeometry F G n r c hFroots hGroots hF hG hE
      (fun i hi j hj a ha hb => (hP i hi j hj a ha hb).2),
    A,B,C₀,hA,?_⟩
  intro i hi
  rw [markedMoment_eq_realTrace F n r c i (fun a ha => (hE i hi a ha).2.1)]
  simpa only [markedFibre,markedMultiplicity,Complex.ofReal_natCast] using hTrace (i:ℝ)

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.markedMultiplicity_sumReal
#print axioms Conjectures.Erdos.P931.UpperEndpoint.markedFibre_disjoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.lateCharge_capacity
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperWeightedCapacity_fromGeometry
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualUpperCapacity
