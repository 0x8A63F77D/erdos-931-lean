module
public import Conjectures.Erdos.P931.LowerEndpointFiveReflection
public import Conjectures.Erdos.P931.LowerEndpointFiveCollision

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace UpperEndpoint
open scoped BigOperators

/-- L4's square sum is exactly invariant under reflection of real early labels. -/
theorem fiveReflect_square_sum (F G : RatFunc ℂ) (hden : F.denom=1) :
    (∑ a : FiveOddIndex,(fiveOddCounts (fiveReflect F) G a)^2)=
      ∑ a : FiveOddIndex,(fiveOddCounts F G a)^2 := by
  unfold fiveOddCounts
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ i : Fin 3,∑ r : Fin 5,
    (fiveOddLayer (fiveReflect F) G j i.val r.val:ℤ)^2)]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ i : Fin 3,∑ r : Fin 5,
    (fiveOddLayer F G j i.val r.val:ℤ)^2)]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤4 := by have := Finset.mem_range.mp hj; omega
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  rw [show 5-1-j=4-j by omega, fiveReflect_layer F G hden (4-j) i.val r.val (by omega), show 4-(4-j)=j by omega]

/-- Normalize the odd exclusive row to row 1, preserving the identical
L4 inequality on the literal root layers. No auxiliary witnesses remain. -/
theorem actualFive_excludes_of_square_bound
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hGre : conjRat G=G)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (hL4 : F.denom=1 → G.denom=1 → 0<endpointExclusiveMultiplicity F G 4 3 →
      3*(∑ a : FiveOddIndex,(fiveOddCounts F G a)^2)≤
        4*(F.num.natDegree:ℤ)^2+7*(F.num.natDegree:ℤ)+3) : False := by
  by_cases heven : ∀ j≤4,∀ a∈endpointExclusiveCell F G 3 j,j%2=0
  · exact actualRatFunc_lowerEndpoint_five_even F G hFroots hGroots hF hG hmode hGre hshare hend heven
  push Not at heven
  obtain ⟨j,hj,a,ha,hodd⟩ := heven
  obtain ⟨d⟩ := actualEndpointGridData F G 4 3 (by decide)
    hFroots hGroots hF hG hmode hshare hend
  obtain ⟨hFden,hGden⟩ := fiveExclusive_polynomial F G hFroots hGroots hF hG hmode d j hj a ha
  have hu : ∀ k≤4,∀ b∈endpointExclusiveCell F G 3 k,k=j := by
    intro k hk b hb
    exact fiveExclusive_label_unique F G hFden hF d k j hk hj b a hb ha
  have hFpos : 0<F.num.natDegree := by rwa [hFden,natDegree_one] at hF
  have hFne (k : ℕ) : F.num-C (k:ℂ)*F.denom≠0 := by
    rw [hFden,mul_one]
    intro he
    have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
    rw [natDegree_C] at hd
    omega
  have haMult : 0<endpointMultiplicity F j a :=
    (rootMultiplicity_pos (hFne j)).mpr ((mem_roots (hFne j)).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1))
  have hmass : 0<endpointExclusiveMultiplicity F G 4 3 := by
    unfold endpointExclusiveMultiplicity
    have hi : (∑ b∈endpointExclusiveCell F G 3 j,endpointMultiplicity F j b)≤
        ∑ k∈Finset.range 5,∑ b∈endpointExclusiveCell F G 3 k,endpointMultiplicity F k b :=
      Finset.single_le_sum (f := fun k : ℕ => ∑ b∈endpointExclusiveCell F G 3 k,endpointMultiplicity F k b)
        (fun k _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega : j<5))
    exact lt_of_lt_of_le (lt_of_lt_of_le haMult (Finset.single_le_sum (fun b _=>Nat.zero_le _) ha)) hi
  have hL := hL4 hFden hGden hmass
  have hjs : j=1 ∨ j=3 := by omega
  rcases hjs with rfl|rfl
  · exact actualFiveOdd_excludes_of_discriminant_bound F G hFroots hGroots hF hG hmode hshare hend hu
      (lt_of_lt_of_le haMult (Finset.single_le_sum (fun b _=>Nat.zero_le _) ha)) hL
  · let R := fiveReflect F
    have hRroots : ∀ z∈R.denom.roots,z=0 := by
      simp [R,fiveReflect_den]
    have hR : R.denom.natDegree<R.num.natDegree := by
      simpa [R,fiveReflect_den,fiveReflect_degree] using hFpos
    have hRmode : (R.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
        (R.num.natDegree=2*R.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree) :=
      Or.inl ⟨by simp [R,fiveReflect_den],by rw [hGden,natDegree_one]⟩
    have hRshare : ∀ z, z≠0 →
        (∃ k∈consecutiveLabels (K:=ℂ) 5,z∈(R.num-C k*R.denom).roots) →
        ∃ i∈consecutiveLabels (K:=ℂ) 3,z∈(G.num-C i*G.denom).roots := by
      intro z hz hex
      obtain ⟨k,hk,hroot⟩ := hex
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
      have hr' : r≤4 := by have := Finset.mem_range.mp hr; omega
      apply hshare z hz
      refine ⟨((4-r:ℕ):ℂ),?_,?_⟩
      · exact Finset.mem_image.mpr ⟨4-r,Finset.mem_range.mpr (by omega),rfl⟩
      · simpa only [R,fiveReflect_fibre F hFden r hr'] using hroot
    have hRend : 5*R.num.natDegree=3*G.num.natDegree+R.num.natDegree := by
      simpa only [R,fiveReflect_degree] using hend
    have hRhole : ∀ k≤4,∀ b∈endpointExclusiveCell R G 3 k,k=1 := by
      intro k hk b hb
      have ho := hu (4-k) (by omega) b (by
        simpa only [R,fiveReflect_exclusive F G hFden k hk] using hb)
      omega
    have haR : a∈endpointExclusiveCell R G 3 1 := by
      simpa only [R,fiveReflect_exclusive F G hFden 1 (by decide)] using ha
    have haRMult : 0<endpointMultiplicity R 1 a := by
      simpa only [R,fiveReflect_mult F hFden 1 (by decide)] using haMult
    have hRex : 0<∑ b∈endpointExclusiveCell R G 3 1,endpointMultiplicity R 1 b :=
      lt_of_lt_of_le haRMult (Finset.single_le_sum (fun b _=>Nat.zero_le _) haR)
    have hRL4 : 3*(∑ a : FiveOddIndex,(fiveOddCounts R G a)^2)≤
        4*(R.num.natDegree:ℤ)^2+7*(R.num.natDegree:ℤ)+3 := by
      simpa only [R,fiveReflect_degree,fiveReflect_square_sum F G hFden] using hL
    exact actualFiveOdd_excludes_of_discriminant_bound R G hRroots hGroots hR hG hRmode
      hRshare hRend hRhole hRex hRL4

/-- Entire actual five-three lower endpoint reduces to the literal weighted
distinct-pair collision bound in polynomial mode. This is the precise
remaining geometric task, not a synthetic certificate proposition. -/
theorem actualFive_excludes_of_collision_budget
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hGre : conjRat G=G)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (hcollision : F.denom=1 → G.denom=1 →
      3*(fiveCollision F G:ℤ)≤
        4*(F.num.natDegree:ℤ)^2-8*(F.num.natDegree:ℤ)+6) : False := by
  apply actualFive_excludes_of_square_bound F G hFroots hGroots hF hG hmode hGre hshare hend
  intro hfd hgd he
  obtain ⟨d⟩ := actualEndpointGridData F G 4 3 (by decide)
    hFroots hGroots hF hG hmode hshare hend
  exact fiveL4_of_collision_budget F G d he (hcollision hfd hgd)

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFive_excludes_of_collision_budget
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveReflect_square_sum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFive_excludes_of_square_bound
