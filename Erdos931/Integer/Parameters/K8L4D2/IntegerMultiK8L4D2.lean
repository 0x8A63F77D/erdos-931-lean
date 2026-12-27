module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

/-! Frozen multi-system (8,4,2) codes="gh"
(g: 8x9, h: 8x9):
full Need coverage, sparse Markowitz LU pivot checks, ALL kernel vectors verified,
and genuine projective composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK8L4D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

namespace Sys0_G
def colsList : List (Col 3) :=
  [
  ⟨1,0,0,by decide⟩,
  ⟨3,0,0,by decide⟩,
  ⟨5,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨0,1,3,by decide⟩
]
theorem colsList_len : colsList.length = 9 := by decide +kernel
def cols (i : Fin 9) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨4,2,0,0,0,1,1⟩,
  ⟨4,3,0,0,0,1,1⟩,
  ⟨5,2,0,0,0,1,1⟩,
  ⟨5,3,0,0,0,1,1⟩,
  ⟨6,2,0,0,0,1,1⟩,
  ⟨6,3,0,0,0,1,1⟩,
  ⟨7,2,0,0,0,1,1⟩,
  ⟨7,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 8 := by decide +kernel
def repSpec (r : Fin 8) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 8) (Fin 9) ℤ :=
  fun r j => specEntry 8 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 8 then i else 8 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 8 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 8, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 8 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 8, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 8 × ℚ) :=
  specComb 8 4 3 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 8 4 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 8 4 3 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 8 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 8 4 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 8 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 8) : ZMod 1009 := rowScaleSpec 8 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 8) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 8) (j : Fin 9) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 8 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 8 (repSpec r).i) (tagModNat 4 (repSpec r).j)
        (repSpec r) (cols j) : ZMod 1009) := by
  have hmr : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hmc : cols j ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact j.isLt)]
    exact List.getElem_mem _
  have hvr := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmr)
  have hvc := of_decide_eq_true (List.all_eq_true.mp cols_valid _ hmc)
  exact specEntry_mod_eq_rowScale_mul (repSpec r) (cols j) hvr.1 hvr.2.1 hvr.2.2 (by decide) (by decide) (by decide) hvc.1 hvc.2

def pivL : List Nat := [0, 3, 4, 1, 2, 5, 6, 7]
theorem pivL_len : pivL.length = 8 := by decide +kernel
def freeL : List Nat := [8]
def invPivL : List Nat := [0, 3, 4, 1, 2, 5, 6, 7, 8]
theorem pivotMap_ok : checkPivotMap 9 8 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 8 ⊕ Fin 1 ≃ Fin 9 := pivotEquivOfLists 9 8 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
theorem rpermMap_ok : checkPermMap 8 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 8) := permOfLists 8 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,949)],
  [(0,949),(1,852)],
  [(0,501),(1,820),(2,689)],
  [(0,949),(2,578),(3,67)],
  [(0,949),(2,735),(3,670),(4,835)],
  [(0,501),(1,820),(2,63),(4,589),(5,527)],
  [(0,4),(1,96),(2,694),(3,369),(4,346),(5,421),(6,812)],
  [(0,4),(1,96),(2,288),(3,441),(4,581),(5,856),(6,907),(7,503)]
]
private theorem uCols_chk_c0 : ((List.range 8).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 8) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [2, 3, 5, 7, 8]
private theorem topCheck_ok : checkTopListN 8 4 2 (5) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 8 4 2 (5) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 9 := by
  have := (checkTopListN_sound 8 4 2 (5) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 9) :
    columnWeight 8 4 2 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (5) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 8 4 2 (5) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 8 4 2 (5) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-8) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 9) :=
  topIndices Finset.univ 8 4 2 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (5)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 9)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def lRows : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,982),(1,1)],
  [(0,3),(2,1)],
  [(0,928),(1,3),(2,27),(3,1)],
  [(0,5),(3,766),(4,1)],
  [(0,874),(1,5),(3,507),(4,982),(5,1)],
  [(0,7),(2,9),(3,766),(4,7),(5,37),(6,1)],
  [(0,820),(1,7),(2,243),(3,516),(4,820),(5,1006),(6,782),(7,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 8).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 8).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 8) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 8 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 8) : checkLRow i.val (lRows.getD i.val []) = true := by
  have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (i.val - 0) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 8) (Fin 9) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 8 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 8 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 8 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 8 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 8) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 9) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 9 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 8 4 2 1009 where
  n := 3
  N := 9
  R := 8
  free := 1
  A := 1
  B := 1
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := pivot_nonzero_ok
  W := 5
  hw := checkWeightLeN_sound 8 4 2 (5) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -8
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 4 (-8) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [147, 710, 883, 905, 539, 128, 873, 270, 1]
private theorem kernel0List_len : kernel0List.length = 9 := by decide +kernel
def kernel0 : Fin 9 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 8 4 colsList kernel0List (repSpecsList.drop 0 |>.take 8) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 8 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 8) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 8).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def poly0 : List Nat := [8, 0, 71, 0, 0, 0, 256, 0, 883, 0, 905]
def poly0Rev : List Nat := [905, 0, 883, 0, 256, 0, 0, 0, 71, 0, 8]
private theorem poly0_acc : topAccumN 4 2 colsList (-8) kernel0List topNat (List.replicate 11 0) = poly0 := by decide +kernel
private theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 10 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys0_G

namespace Sys1_H
def colsList : List (Col 3) :=
  [
  ⟨1,1,0,by decide⟩,
  ⟨3,1,0,by decide⟩,
  ⟨0,0,1,by decide⟩,
  ⟨2,0,1,by decide⟩,
  ⟨4,0,1,by decide⟩,
  ⟨0,2,1,by decide⟩,
  ⟨1,1,2,by decide⟩,
  ⟨0,0,3,by decide⟩,
  ⟨2,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 9 := by decide +kernel
def cols (i : Fin 9) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨4,2,0,0,0,1,1⟩,
  ⟨4,3,0,0,0,1,1⟩,
  ⟨5,2,0,0,0,1,1⟩,
  ⟨5,3,0,0,0,1,1⟩,
  ⟨6,2,0,0,0,1,1⟩,
  ⟨6,3,0,0,0,1,1⟩,
  ⟨7,2,0,0,0,1,1⟩,
  ⟨7,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 8 := by decide +kernel
def repSpec (r : Fin 8) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 8) (Fin 9) ℤ :=
  fun r j => specEntry 8 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 8 then i else 8 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 8 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 8, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 8 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 8, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 8 × ℚ) :=
  specComb 8 4 3 1 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 8 4 1 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 8 4 3 1 1 1 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 8 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 8 4 1 1 1 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 8 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 8) : ZMod 1009 := rowScaleSpec 8 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 8) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 8) (j : Fin 9) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 8 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 8 (repSpec r).i) (tagModNat 4 (repSpec r).j)
        (repSpec r) (cols j) : ZMod 1009) := by
  have hmr : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hmc : cols j ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact j.isLt)]
    exact List.getElem_mem _
  have hvr := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmr)
  have hvc := of_decide_eq_true (List.all_eq_true.mp cols_valid _ hmc)
  exact specEntry_mod_eq_rowScale_mul (repSpec r) (cols j) hvr.1 hvr.2.1 hvr.2.2 (by decide) (by decide) (by decide) hvc.1 hvc.2

def pivL : List Nat := [0, 1, 2, 5, 4, 3, 6, 7]
theorem pivL_len : pivL.length = 8 := by decide +kernel
def freeL : List Nat := [8]
def invPivL : List Nat := [0, 1, 2, 5, 4, 3, 6, 7, 8]
theorem pivotMap_ok : checkPivotMap 9 8 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 8 ⊕ Fin 1 ≃ Fin 9 := pivotEquivOfLists 9 8 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 4, 2, 3, 1, 5, 6, 7]
def invRpermL : List Nat := [0, 4, 2, 3, 1, 5, 6, 7]
theorem rpermMap_ok : checkPermMap 8 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 8) := permOfLists 8 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,949)],
  [(0,949),(1,872)],
  [(0,501),(2,689)],
  [(0,501),(2,689),(3,420)],
  [(0,501),(1,179),(2,649),(3,187),(4,984)],
  [(0,501),(1,589),(2,147),(4,502),(5,949)],
  [(0,4),(1,480),(2,598),(3,764),(4,719),(5,43),(6,283)],
  [(0,572),(1,28),(2,892),(3,622),(4,250),(5,947),(6,405),(7,475)]
]
private theorem uCols_chk_c0 : ((List.range 8).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 8) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [1, 4, 5, 6, 8]
private theorem topCheck_ok : checkTopListN 8 4 2 (5) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 8 4 2 (5) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 9 := by
  have := (checkTopListN_sound 8 4 2 (5) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 9) :
    columnWeight 8 4 2 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (5) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 8 4 2 (5) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 8 4 2 (5) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-9) (1) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 9) :=
  topIndices Finset.univ 8 4 2 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (5)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 9)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def lRows : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,5),(1,1)],
  [(0,3),(1,202),(2,1)],
  [(0,766),(1,791),(2,816),(3,1)],
  [(0,928),(2,269),(3,403),(4,1)],
  [(0,604),(1,928),(2,336),(3,1006),(4,975),(5,1)],
  [(0,7),(1,810),(2,9),(4,281),(5,605),(6,1)],
  [(0,442),(1,984),(2,955),(3,21),(4,452),(5,401),(6,250),(7,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 8).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 8).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 8) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 8 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 8 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 8) : checkLRow i.val (lRows.getD i.val []) = true := by
  have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (i.val - 0) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 8) (Fin 9) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 8 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 8 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 8 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 8 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 8) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 9) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 9 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 8 4 2 1009 where
  n := 3
  N := 9
  R := 8
  free := 1
  A := 1
  B := 1
  hn := by decide
  hA := by decide
  hB := by decide
  cols := cols
  U := rowMatrix
  comb := comb
  cover := exactCover_ok
  pivot := pivot
  pivot_nonzero := pivot_nonzero_ok
  W := 5
  hw := checkWeightLeN_sound 8 4 2 (5) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 1
  exponent_bounds := checkExpBoundsN_sound 4 (-9) (1) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [868, 867, 711, 326, 997, 924, 888, 50, 1]
private theorem kernel0List_len : kernel0List.length = 9 := by decide +kernel
def kernel0 : Fin 9 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 8 4 colsList kernel0List (repSpecsList.drop 0 |>.take 8) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 8 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 8) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 8).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def poly0 : List Nat := [8, 0, 0, 0, 525, 0, 985, 0, 839, 0, 867]
def poly0Rev : List Nat := [867, 0, 839, 0, 985, 0, 525, 0, 0, 0, 8]
private theorem poly0_acc : topAccumN 4 2 colsList (-9) kernel0List topNat (List.replicate 11 0) = poly0 := by decide +kernel
private theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 10 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys1_H

def coverPolysRev : List (List Nat) := [Sys0_G.poly0Rev, Sys1_H.poly0Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_G.system.value Sys0_G.kernel0 1 0 ≠ 0 := by
  rw [Sys0_G.value0_formula, evalHomogFrom_one_zero Sys0_G.poly0 0 10 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 8 4 2 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Sys0_G.poly0_rev] at hne
      refine ⟨Sys0_G.system, Sys0_G.kernel0, Sys0_G.kernel0_ok, ?_⟩
      rw [Sys0_G.value0_formula, show 10 = Sys0_G.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_G.poly0 t]
    · rw [← Sys1_H.poly0_rev] at hne
      refine ⟨Sys1_H.system, Sys1_H.kernel0, Sys1_H.kernel0_ok, ?_⟩
      rw [Sys1_H.value0_formula, show 10 = Sys1_H.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys1_H.poly0 t]
  · exact ⟨Sys0_G.system, Sys0_G.kernel0, Sys0_G.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 8) (centeredLabels 4) F G).card ≤ 1)
    (hD : G.M = 2 * F.M) : False :=
  no_centered_of_projective_exclusion 8 4 2 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK8L4D2

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys0_G.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys0_G.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys0_G.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys0_G.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys0_G.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys1_H.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys1_H.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys1_H.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys1_H.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.Sys1_H.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L4D2.no_centered
