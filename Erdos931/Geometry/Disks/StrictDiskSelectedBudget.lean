module
public import Erdos931.Geometry.Disks.StrictDiskLocalMarkLift

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

omit [CharZero K] [IsAlgClosed K] in
theorem strictDisk_fiber_inter_card_le (F : InfinityPoleMap K) (c : K) (B : Finset K) :
    (B∩F.fiberSet c).card≤strictDiskAnchorCount (F.fiberPoly c).roots B := by
  have he : B∩F.fiberSet c=((F.fiberPoly c).roots.filter (fun a=>a∈B)).toFinset := by
    ext a
    simp [InfinityPoleMap.fiberSet,and_comm]
  rw [he]
  exact Multiset.toFinset_card_le _

omit [CharZero K] in
/-- Per-early-label capacity for an arbitrary selected set of
distinct eligible literal children. This bound is the actual
degree of the reduced map, not an assumed charge capacity. -/
theorem strictDisk_selected_early_cap (O : ValuationSubring K) (A C : Finset K)
    (J : Finset (Finset K))
    (F : InfinityPoleMap K) (i : O) (hP : ∀ a∈(F.fiberPoly (i:K)).roots,a∈A)
    (hQ : ∀ a∈F.map.denom.roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hJ : J⊆strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max f.num.natDegree f.denom.natDegree)
    (hVr : V.map (IsLocalRing.residue O)≠0)
    (hn : ∀ B∈J,strictDiskAnchorCount F.map.denom.roots B=0) :
    ((J.biUnion id)∩F.fiberSet (i:K)).card≤max f.num.natDegree f.denom.natDegree := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  let R := f.num-Polynomial.C (IsLocalRing.residue O i)*f.denom
  have hR : R≠0 := strictDisk_nonconstant_fiber f hd _
  have he : (J.biUnion id)∩F.fiberSet (i:K)=J.biUnion (fun B=>B∩F.fiberSet (i:K)) := by
    ext a
    simp
    tauto
  let σ := strictDiskChildResidue O x τ
  have hinj := strictDisk_child_residue_injective O A C x τ hτ r hrs hC hx hgap
  have hsum : ∑ B∈J,strictDiskAnchorCount (F.fiberPoly (i:K)).roots B=
      ∑ z∈J.image σ,rootMultiplicity z R := by
    rw [Finset.sum_image (hinj.mono hJ)]
    apply Finset.sum_congr rfl
    intro B hB
    exact strictDisk_child_mark_mass O A C B F i hP hQ x τ c hτ hc r hrs hC hx (hJ hB) hgap
      U V hU hV f hf hd hVr (hn B hB)
  rw [he]
  calc
    _ ≤ ∑ B∈J,(B∩F.fiberSet (i:K)).card := Finset.card_biUnion_le
    _ ≤ ∑ B∈J,strictDiskAnchorCount (F.fiberPoly (i:K)).roots B :=
      Finset.sum_le_sum (fun B _=>strictDisk_fiber_inter_card_le F _ B)
    _ = ∑ z∈J.image σ,rootMultiplicity z R := hsum
    _ ≤ ∑ z∈(J.image σ∪R.roots.toFinset),rootMultiplicity z R :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _=>Nat.zero_le _)
    _ = R.natDegree := rootMultiplicity_sum R _ (fun a ha=>Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ max f.num.natDegree f.denom.natDegree := by
      unfold R
      exact (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le _ _))

omit [IsAlgClosed K] in
/-- A literal child contributes late ramification mass at least
its root mass in any one of its original label fibers. -/
theorem strictDisk_child_late_charge (G : InfinityPoleMap K) (T : Finset K)
    (j : K) (hj : j∈T) (B : Finset K) :
    strictDiskAnchorCount (G.fiberPoly j).roots B≤
      ∑ a∈B∩G.marks T,(rootMultiplicity a G.W+1) := by
  classical
  let R := G.fiberPoly j
  let V := B∩G.fiberSet j
  have hsum : strictDiskAnchorCount R.roots B=∑ a∈V,rootMultiplicity a R := by
    unfold strictDiskAnchorCount
    have hV : V=(R.roots.filter (fun a=>a∈B)).toFinset := by
      ext a
      simp [V,R,InfinityPoleMap.fiberSet,and_comm]
    rw [hV,←Multiset.toFinset_sum_count_eq]
    apply Finset.sum_congr rfl
    intro a ha
    have hmem := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2
    rw [Multiset.count_filter,ite_eq_left hmem,count_roots]
  have hsub : V⊆B∩G.marks T := by
    intro a ha
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,Finset.mem_biUnion.mpr
      ⟨j,hj,(Finset.mem_inter.mp ha).2⟩⟩
  rw [hsum]
  calc
    _ = ∑ a∈V,(rootMultiplicity a G.W+1) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hp := (rootMultiplicity_pos (G.fiberPoly_ne_zero j)).mpr
        ((mem_roots (G.fiberPoly_ne_zero j)).mp (Multiset.mem_toFinset.mp (Finset.mem_inter.mp ha).2))
      have he := G.fiber_local_ramification j a hp
      change rootMultiplicity a (G.fiberPoly j)=_
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_selected_early_cap
#print axioms Conjectures.Erdos.P931.strictDisk_child_late_charge
