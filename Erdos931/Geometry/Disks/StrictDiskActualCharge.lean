module
public import Erdos931.Geometry.Disks.StrictDiskGlobalData
public import Erdos931.Geometry.Disks.StrictDiskSelectedDisjoint
public import Erdos931.Geometry.Disks.StrictDiskCharge

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- The precise local selected-boundary witness used for final
actual prime charge. Each child is a genuine lower-level cluster,
contains no original early pole, and supplies actual late marked
mass; the early-label budget is within that boundary alone. -/
def StrictDiskLocalChargeWitness (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (p : ℕ) (F G : InfinityPoleMap K) (S T : Finset K)
    (v : ℕ×Finset K) : Prop :=
  ∃ J : Finset (Finset K),
    J⊆strictDiskLevelChildren O A v.2 (ρ v.1) ∧
    (p-1)*strictDiskVertexDegree O A ρ F.map.num F.map.denom v≤J.card ∧
    (∀ B∈J,strictDiskAnchorCount F.map.denom.roots B=0) ∧
    (∀ B∈J,p≤∑ a∈B∩G.marks T,(rootMultiplicity a G.W+1)) ∧
    (∀ c∈S,(((J.biUnion (fun B=>B∩G.marks T)))∩F.fiberSet c).card≤
      strictDiskVertexDegree O A ρ F.map.num F.map.denom v)

/-- Global actual charge from the local prime-to-p boundary witnesses:
degree congruence, within-boundary disjointness, across-boundary
disjointness and late containment are all derived from actual
finite disk geometry; only individual marked-fiber estimates remain
in the witness. -/
theorem strictDisk_actual_charge (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p : ℕ) (F G : InfinityPoleMap K) (S T : Finset K)
    (H : StrictDiskGlobalData O A ρ n F.map.num F.map.denom G.map.num G.map.denom F.M G.M)
    (hQ : ∀ a∈F.map.denom.roots,a∈A)
    (hlocal : ∀ v∈strictDiskSelected O A ρ n p F.map.num F.map.denom,
      StrictDiskLocalChargeWitness O A ρ p F G S T v)
    (hx : ((G.marks T)\(F.marks S)).card+G.b≤2) :
    (p*(p-1)-S.card)*(F.M%p)≤G.M := by
  classical
  let Sel := strictDiskSelected O A ρ n p F.map.num F.map.denom
  let d := strictDiskVertexDegree O A ρ F.map.num F.map.denom
  let J (v : ℕ×Finset K) : Finset (Finset K) :=
    if h : v∈Sel then (hlocal v h).choose else ∅
  let U (_v : ℕ×Finset K) (B : Finset K) : Finset K := B∩G.marks T
  have hj (v : ℕ×Finset K) (hv : v∈Sel) :
      J v⊆strictDiskLevelChildren O A v.2 (ρ v.1) ∧
      (p-1)*d v≤(J v).card ∧
      (∀ B∈J v,strictDiskAnchorCount F.map.denom.roots B=0) ∧
      (∀ B∈J v,p≤∑ a∈U v B,(rootMultiplicity a G.W+1)) ∧
      (∀ c∈S,(((J v).biUnion (U v))∩F.fiberSet c).card≤d v) := by
    unfold J
    rw [dite_eq_left hv]
    exact (hlocal v hv).choose_spec
  have hsum : ∃ q : ℕ,F.M=(∑ v∈Sel,d v)+p*q :=
    strictDisk_selected_degree_mod O A ρ n p F.map.num F.map.denom H.earlyDegreeSum
  have hP0 : F.map.num≠0 := by
    intro h
    have hh := F.degree_lt
    rw [h,natDegree_zero] at hh
    omega
  have hwithin : ∀ v∈Sel,(J v : Set (Finset K)).PairwiseDisjoint (U v) := by
    intro v hv B hB C hC hne
    have hdis := strictDisk_level_children_disjoint O A v.2 B C (ρ v.1)
      ((hj v hv).1 hB) ((hj v hv).1 hC) hne
    exact Finset.disjoint_left.mpr (fun a ha hc=>Finset.disjoint_left.mp hdis
      (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hc).1)
  have hcross : (Sel : Set (ℕ×Finset K)).PairwiseDisjoint (fun v=>(J v).biUnion (U v)) := by
    intro v hv w hw hne
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨B,hB,ha⟩:=Finset.mem_biUnion.mp ha
    obtain ⟨E,hE,hb⟩:=Finset.mem_biUnion.mp hb
    have hB' := (hj v hv).1 hB
    have hE' := (hj w hw).1 hE
    have hnoB := (hj v hv).2.2.1 B hB
    have hnoE := (hj w hw).2.2.1 E hE
    have hd := strictDisk_selected_children_disjoint O A v.2 w.2 B E
      ρ n p v.1 w.1 F.map.num F.map.denom G.map.num G.map.denom
      H.grid hP0 F.map.denom_ne_zero hQ hv hw hB' hE' hnoB hnoE hne
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
  exact strictDisk_charge F G S T p Sel d J U hsum
    (fun v hv=>(hj v hv).2.1) hwithin hcross
    (fun _ _ _ _ a ha=>(Finset.mem_inter.mp ha).2)
    (fun v hv=>(hj v hv).2.2.2.1)
    (fun v hv=>(hj v hv).2.2.2.2) hx

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_actual_charge
