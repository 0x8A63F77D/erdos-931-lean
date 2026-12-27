module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2Ker0
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2Ker1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks IntegerBernsteinChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def topNat : List Nat := [10,19,26,31,34,45,54,61,66,69,80,89,96,101,104,115,124,131,136,139,150,159,166,171,174,185,194,201,206,209,220,229,236,241,244,255,264,271,276,279,290,299,306,311,314,325,334,341,346,349,360,369,376,381,384,395,404,411,416,419,430,439,446,451,454,465,474,481,486,489]
private theorem topCheck_ok : checkTopListN 5 3 2 20 colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 5 3 2 20 colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 490 := by
  have := (checkTopListN_sound 5 3 2 20 colsList 0 topNat topCheck_ok).2.1 i hi; rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 490) : columnWeight 5 3 2 (colsList.getD j ⟨0, 0, 0, by decide⟩).u (colsList.getD j ⟨0, 0, 0, by decide⟩).v (colsList.getD j ⟨0, 0, 0, by decide⟩).s = 20 ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 5 3 2 20 colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 5 3 2 20 colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-26) (8) colsList topNat = true := by decide +kernel
def topColumns : Finset (Fin 490) := topIndices Finset.univ 5 3 2 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) 20
theorem top_ok' : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 490)) topNat_lt).toFinset := by
  ext i; simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

theorem poly0_acc : topAccumN 3 2 colsList (-26) kernel0List topNat (List.replicate 35 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem poly1_acc : topAccumN 3 2 colsList (-26) kernel1List topNat (List.replicate 35 0) = poly1 := by decide +kernel
theorem poly1_rev : poly1.reverse = poly1Rev := by decide +kernel

def coverPolysRev : List (List Nat) := [poly0Rev, poly1Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel
theorem affine_nonzero (t : ZMod 1009) : ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
