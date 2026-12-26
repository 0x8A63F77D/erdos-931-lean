module
public import Conjectures.Erdos.P931.LowerEndpointDiscriminantBudget

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

/-- For each late label, identify the formal-branch collision weight
with the original grid sum, in polynomial mode. -/
theorem fiveGrid_collision_fibre (F G : RatFunc ℂ)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (hF : 0<F.num.natDegree) (i : Fin 3)
    (hLate : ∀ a∈(G.num-C (i.val:ℂ)*G.denom).roots,
      a≠0 ∧ ∃ j : ℕ,j≤4 ∧ a∈(F.num-C (j:ℂ)*F.denom).roots) :
    branchCollisionWeight F.num (G.num-C (i.val:ℂ)).roots.toFinset =
      ∑ j∈Finset.range 5,∑ a∈endpointSharedCell F G j i.val,
        ∑ b∈(endpointSharedCell F G j i.val).erase a,
          min (endpointMultiplicity F j a) (endpointMultiplicity F j b) := by
  classical
  unfold branchCollisionWeight
  let S := (G.num-C (i.val:ℂ)*G.denom).roots.toFinset
  let U := fun a : ℂ => ∑ b∈S.erase a, if F.num.eval a=F.num.eval b then
    min (rootMultiplicity a (F.num-C (F.num.eval a)))
      (rootMultiplicity b (F.num-C (F.num.eval a))) else 0
  let W := fun (j : ℕ) (a : ℂ) => ∑ b∈(endpointSharedCell F G j i.val).erase a,
    min (endpointMultiplicity F j a) (endpointMultiplicity F j b)
  change (∑ a∈(G.num-C (i.val:ℂ)).roots.toFinset,_) = _
  have hFne (j : ℕ) : F.num-C (j:ℂ)*F.denom≠0 := by
    rw [hFden,mul_one]
    intro he
    have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
    rw [natDegree_C] at hd
    omega
  have hv (j : ℕ) (a : ℂ) : a∈(F.num-C (j:ℂ)*F.denom).roots ↔ F.num.eval a=(j:ℂ) := by
    rw [mem_roots (hFne j)]
    simp [IsRoot,hFden,sub_eq_zero]
  have h := endpointLateFibre_regroup F G 4 i.val U W
    (by simp [hFden]) (by simpa [hFden] using hF) hLate
    (by
      intro j a ha _
      have ha' := (hv j a).mp ha
      dsimp only [U,W]
      rw [ha']
      have hS : (endpointSharedCell F G j i.val).erase a =
          (S.erase a).filter (fun b=>F.num.eval b=(j:ℂ)) := by
        ext b
        simp only [endpointSharedCell,S,Finset.mem_erase,Finset.mem_filter,hv]
        tauto
      rw [hS,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hb' : F.num.eval b=(j:ℂ)
      · simp only [hb',ite_true,endpointMultiplicity,hFden,mul_one]
      · simp [hb',Ne.symm hb'])
  simpa only [S,U,W,hGden,mul_one] using h

/-- The entire actual grid charge is precisely the sum of marked
fibre collision weights at the three late labels. -/
theorem fiveGrid_collision_total (F G : RatFunc ℂ)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (hF : 0<F.num.natDegree) (hG : 0<G.num.natDegree)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree) :
    (∑ y∈consecutiveLabels (K:=ℂ) 3,
      branchCollisionWeight F.num (G.num-C y).roots.toFinset)=fiveCollision F G := by
  classical
  obtain ⟨c,hc,hID,hW,hLate,hzero⟩ := actualEndpointMarkerGeometry F G 4 3 (by decide)
    (by simp [hFden]) (by simp [hGden]) (by simpa [hFden] using hF)
    (by simpa [hGden] using hG) (Or.inl ⟨by simp [hFden],by simp [hGden]⟩) hshare hend
  unfold consecutiveLabels
  rw [Finset.sum_image (fun a ha b hb hab => Nat.cast_injective hab)]
  rw [← Fin.sum_univ_eq_sum_range]
  unfold fiveCollision
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply fiveGrid_collision_fibre F G hFden hGden hF i
  intro a ha
  obtain ⟨hne,hm,hj⟩ := hLate i.val i.isLt a ha
  exact ⟨hne,hj⟩

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveGrid_collision_fibre
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveGrid_collision_total
