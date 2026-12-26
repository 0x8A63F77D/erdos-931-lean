module
public import Conjectures.Erdos.P931.LowerEndpointGridDiscriminant

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

@[expose] def criticalValues (g : K[X]) : Finset K :=
  g.derivative.roots.toFinset.image (fun a=>g.eval a)

@[expose] def criticalCharge (g : K[X]) (y : K) : ℕ :=
  ∑ a∈g.derivative.roots.toFinset.filter (fun a=>g.eval a=y),
    rootMultiplicity a g.derivative

/-- The critical-value pushforward preserves total finite ramification. -/
theorem criticalCharge_total [IsAlgClosed K] [CharZero K] (g : K[X]) :
    ∑ y∈criticalValues g,criticalCharge g y=g.natDegree-1 := by
  unfold criticalValues criticalCharge
  rw [Finset.sum_fiberwise_of_maps_to (fun a ha=>Finset.mem_image_of_mem _ ha)]
  simp only [← count_roots]
  rw [Multiset.toFinset_sum_count_eq,IsAlgClosed.card_roots_eq_natDegree,natDegree_derivative]

/-- In the actual 5+3 endpoint no finite critical value is a marked late
label. -/
theorem fiveCriticalValues_disjoint (F G : RatFunc ℂ)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (hF : 0<F.num.natDegree) (hG : 0<G.num.natDegree)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree) :
    Disjoint (consecutiveLabels (K:=ℂ) 3) (criticalValues G.num) := by
  classical
  obtain ⟨hUnmarked,hTotal⟩ := actualFive_unmarked_ramification F G hFden hGden hF hG hshare hend
  rw [Finset.disjoint_left]
  intro y hy hm
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
  apply hUnmarked a (Multiset.mem_toFinset.mp ha) i (Finset.mem_range.mp hi)
  rw [hGden,mul_one]
  have hne : G.num-C (i:ℂ)≠0 := by
    intro h
    have hd := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_C] at hd
    omega
  exact (mem_roots hne).mpr (by simpa [IsRoot,sub_eq_zero] using he)

/-- Actual finite collision and critical-value contributions combine
against one discriminant degree. The only still-unproved local ingredient
is the per-critical-value root-multiplicity lower bound. -/
theorem fiveCollision_add_ramification_le_degree (F G : RatFunc ℂ)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (hF : 0<F.num.natDegree) (hG : 0<G.num.natDegree)
    (hgen : IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (hcritical : ∀ y∈criticalValues G.num,
      criticalCharge G.num y≤rootMultiplicity y (fibreCollisionResultant F.num G.num)) :
    fiveCollision F G+(G.num.natDegree-1)≤(fibreCollisionResultant F.num G.num).natDegree := by
  classical
  obtain ⟨c,hc,hID,hW,hLate,hzero⟩ := actualEndpointMarkerGeometry F G 4 3 (by decide)
    (by simp [hFden]) (by simp [hGden]) (by simpa [hFden] using hF)
    (by simpa [hGden] using hG) (Or.inl ⟨by simp [hFden],by simp [hGden]⟩) hshare hend
  have hs : ∀ y∈consecutiveLabels (K:=ℂ) 3,∀ a∈(G.num-C y).roots,
      rootMultiplicity a (G.num-C y)=1 := by
    intro y hy a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have e := (hLate i (Finset.mem_range.mp hi) a (by simpa [hGden] using ha)).2.1
    simpa [hGden] using e
  have b := marked_and_unmarked_collision_budget F.num G.num (consecutiveLabels (K:=ℂ) 3)
    (criticalValues G.num) (criticalCharge G.num) hG
    (fibreCollisionResultant_ne_zero F G hFden hGden hgen hG)
    hs hcritical (fiveCriticalValues_disjoint F G hFden hGden hF hG hshare hend)
  rw [fiveGrid_collision_total F G hFden hGden hF hG hshare hend,criticalCharge_total] at b
  exact b

/-- Scalar closure of L4, after the actual discriminant infinity and
critical-value bounds are supplied. The degree ratio forces M=3r,D=4r. -/
theorem fiveCollision_budget_of_degree (F G : RatFunc ℂ)
    (hF : 0<F.num.natDegree)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (hfinite : fiveCollision F G+(G.num.natDegree-1)≤(fibreCollisionResultant F.num G.num).natDegree)
    (hinfty : (fibreCollisionResultant F.num G.num).natDegree≤
      F.num.natDegree*(G.num.natDegree-1)-(F.num.natDegree/3-1)) :
    3*(fiveCollision F G:ℤ)≤4*(F.num.natDegree:ℤ)^2-8*(F.num.natDegree:ℤ)+6 := by
  let r := F.num.natDegree/3
  have hm : F.num.natDegree=3*r := by dsimp [r]; omega
  have hd : G.num.natDegree=4*r := by omega
  have hr : 0<r := by omega
  have hdeg : 3*r*(4*r-1)≥r-1 := by
    have h1 : r≤3*r := by omega
    have h2 : 1≤4*r-1 := by omega
    exact (Nat.sub_le _ _).trans (h1.trans (by simpa using Nat.mul_le_mul_left (3*r) h2))
  rw [hd] at hfinite
  rw [hm,hd] at hinfty
  have hM : (3*r)/3=r := by omega
  rw [hM] at hinfty
  have h := hfinite.trans hinfty
  have h' := (Nat.le_sub_iff_add_le hdeg).mp h
  have hz : (fiveCollision F G:ℤ)+(4*(r:ℤ)-1)+((r:ℤ)-1)≤3*(r:ℤ)*(4*(r:ℤ)-1) := by
    have hh : 1≤4*r := by omega
    have hr' : 1≤r := by omega
    exact_mod_cast h' 
  rw [hm]
  push_cast
  nlinarith only [hz]

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.criticalCharge_total
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveCriticalValues_disjoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveCollision_add_ramification_le_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveCollision_budget_of_degree
