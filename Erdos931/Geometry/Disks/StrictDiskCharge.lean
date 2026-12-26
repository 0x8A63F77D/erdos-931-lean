module
public import Erdos931.Geometry.Disks.StrictDiskSeparableBudget

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
/-- Actual early marks in a union of selected directions: it suffices
to bound each complete early-label fiber separately. -/
theorem strictDisk_earlyCap (F : InfinityPoleMap K) (S U : Finset K) (n : ℕ)
    (hcap : ∀ c∈S,(U∩F.fiberSet c).card≤n) :
    (U∩F.marks S).card≤S.card*n := by
  classical
  have he : U∩F.marks S=S.biUnion fun c=>U∩F.fiberSet c := by
    ext a
    simp only [InfinityPoleMap.marks,Finset.mem_inter,Finset.mem_biUnion]
    constructor
    · rintro ⟨ha,c,hc,hac⟩
      exact ⟨c,hc,ha,hac⟩
    · rintro ⟨c,hc,ha,hac⟩
      exact ⟨ha,c,hc,hac⟩
  rw [he]
  calc
    _ ≤ ∑ c∈S,(U∩F.fiberSet c).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈S,n := Finset.sum_le_sum hcap
    _ = _ := Finset.sum_const_nat (fun _ _=>rfl)

/-- The direction charge counts genuine characteristic-zero fiber
multiplicities through the actual late Wronskian.  The inputs concern
individual disjoint directions, not the desired total inequality. -/
theorem strictDisk_charge {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (F G : InfinityPoleMap K) (S T : Finset K) (p : ℕ)
    (B : Finset ι) (n : ι→ℕ) (J : ι→Finset κ) (U : ι→κ→Finset K)
    (hq : ∃ q : ℕ,F.M=(∑ i∈B,n i)+p*q)
    (hcard : ∀ i∈B,(p-1)*n i≤(J i).card)
    (hdisj : ∀ i∈B,(J i : Set κ).PairwiseDisjoint (U i))
    (hdisjB : (B : Set ι).PairwiseDisjoint (fun i=>(J i).biUnion (U i)))
    (hlate : ∀ i∈B,∀ j∈J i,U i j⊆G.marks T)
    (hmass : ∀ i∈B,∀ j∈J i,p≤∑ a∈U i j,(rootMultiplicity a G.W+1))
    (hearly : ∀ i∈B,∀ c∈S,(((J i).biUnion (U i))∩F.fiberSet c).card≤n i)
    (hx : ((G.marks T)\(F.marks S)).card+G.b≤2) :
    (p*(p-1)-S.card)*(F.M%p)≤G.M := by
  classical
  let V : ι→Finset K := fun i=>(J i).biUnion (U i)
  let A : Finset K := B.biUnion V
  let N : ℕ := ∑ i∈B,n i
  have hsub : A⊆G.marks T := by
    intro a ha
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp hai
    exact hlate i hi j hj haj
  have hm1 : p*(p-1)*N≤∑ a∈A,(rootMultiplicity a G.W+1) := by
    unfold N A
    rw [Finset.sum_biUnion hdisjB,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    change p*(p-1)*n i≤∑ a∈(J i).biUnion (U i),(rootMultiplicity a G.W+1)
    rw [Finset.sum_biUnion (hdisj i hi),mul_assoc]
    calc
      _ ≤ p*(J i).card := Nat.mul_le_mul_left _ (hcard i hi)
      _ = ∑ _∈J i,p := by rw [Finset.sum_const_nat (fun _ _=>rfl),mul_comm]
      _ ≤ _ := Finset.sum_le_sum (hmass i hi)
  have hm2 : (∑ a∈A,rootMultiplicity a G.W)+2≤G.M+G.b := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f:=fun a=>rootMultiplicity a G.W) (fun _ _ _=>Nat.zero_le _)
    have h1 := G.strictDisk_budget G.W_ne_zero T
    omega
  have hm3 : (A∩F.marks S).card≤S.card*N := by
    have he : A∩F.marks S=B.biUnion (fun i=>V i∩F.marks S) := by
      ext a
      simp only [A,Finset.mem_inter,Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨i,hi,ha⟩,hf⟩
        exact ⟨i,hi,ha,hf⟩
      · rintro ⟨i,hi,ha,hf⟩
        exact ⟨⟨i,hi,ha⟩,hf⟩
    rw [he]
    calc
      _ ≤ ∑ i∈B,(V i∩F.marks S).card := Finset.card_biUnion_le
      _ ≤ ∑ i∈B,S.card*n i := Finset.sum_le_sum
        (fun i hi=>strictDisk_earlyCap F S (V i) (n i) (hearly i hi))
      _ = _ := by rw [←Finset.mul_sum]
  have hm4 : (A\(F.marks S)).card≤((G.marks T)\(F.marks S)).card :=
    Finset.card_le_card (fun a ha=>Finset.mem_sdiff.mpr
      ⟨hsub (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩)
  have hA := Finset.card_inter_add_card_sdiff A (F.marks S)
  have hsum : (∑ a∈A,(rootMultiplicity a G.W+1))=
      (∑ a∈A,rootMultiplicity a G.W)+A.card := by
    simp [Finset.sum_add_distrib]
  have hcharge : p*(p-1)*N≤G.M+S.card*N := by omega
  have hmod : F.M%p≤N := by
    obtain ⟨q,hq⟩ := hq
    change F.M=N+p*q at hq
    rw [hq,Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  by_cases hp : p*(p-1)≤S.card
  · simp [Nat.sub_eq_zero_of_le hp]
  · have hp' : S.card≤p*(p-1) := by omega
    have he : p*(p-1)*N=(p*(p-1)-S.card)*N+S.card*N := by
      rw [←Nat.add_mul,Nat.sub_add_cancel hp']
    have hfin : (p*(p-1)-S.card)*N≤G.M := by omega
    exact (Nat.mul_le_mul_left _ hmod).trans hfin

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_earlyCap
#print axioms Conjectures.Erdos.P931.strictDisk_charge
