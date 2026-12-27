module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys0_G
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsList : List (Col 3) :=
  [
  ⟨1,0,0,by decide⟩,
  ⟨3,0,0,by decide⟩,
  ⟨5,0,0,by decide⟩,
  ⟨7,0,0,by decide⟩,
  ⟨9,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨0,0,1,by decide⟩,
  ⟨2,0,1,by decide⟩,
  ⟨4,0,1,by decide⟩,
  ⟨6,0,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨0,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 13 := by decide +kernel
def cols (i : Fin 13) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨6,1,0,0,0,1,1⟩,
  ⟨6,2,0,0,0,1,1⟩,
  ⟨7,1,0,0,0,1,1⟩,
  ⟨7,2,0,0,0,1,1⟩,
  ⟨8,1,0,0,0,1,1⟩,
  ⟨8,2,0,0,0,1,1⟩,
  ⟨9,1,0,0,0,1,1⟩,
  ⟨9,2,0,0,0,1,1⟩,
  ⟨10,1,0,0,0,1,1⟩,
  ⟨10,2,0,0,0,1,1⟩,
  ⟨11,1,0,0,0,1,1⟩,
  ⟨11,2,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 12 := by decide +kernel
def repSpec (r : Fin 12) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 12) (Fin 13) ℤ :=
  fun r j => specEntry 12 3 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 12 then i else 12 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 3 then j else 3 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 4, 5, 0, 6, 7, 0, 8, 9, 0, 10, 11]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 3 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 12 :=
  ⟨(collapsedBaseTable.getD (((ri * 3 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 12, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 12 :=
  let base := groupBaseTable.getD (((a.i * 3 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 12, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 12 × ℚ) :=
  specComb 12 3 3 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 12 3 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 12 3 3 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 12 3 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 12 3 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 12 ∧ rs.j < 3 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 12) : ZMod 1009 := rowScaleSpec 12 3 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 12) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 12) (j : Fin 13) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 12 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
        (tagModNat 12 (repSpec r).i) (tagModNat 3 (repSpec r).j)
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

def pivL : List Nat := [5, 0, 2, 6, 4, 7, 3, 8, 1, 9, 10, 11]
theorem pivL_len : pivL.length = 12 := by decide +kernel
def freeL : List Nat := [12]
def invPivL : List Nat := [1, 8, 2, 6, 4, 0, 3, 5, 7, 9, 10, 11, 12]
theorem pivotMap_ok : checkPivotMap 13 12 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 12 ⊕ Fin 1 ≃ Fin 13 := pivotEquivOfLists 13 12 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def invRpermL : List Nat := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem rpermMap_ok : checkPermMap 12 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 12) := permOfLists 12 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,30)],
  [(0,512),(1,945)],
  [(0,512),(1,945),(2,784)],
  [(0,681),(1,927),(2,159),(3,899)],
  [(0,512),(1,945),(2,721),(4,1002)],
  [(0,681),(1,927),(2,472),(3,619),(4,488),(5,811)],
  [(0,512),(1,945),(2,475),(4,803),(6,315)],
  [(0,681),(1,927),(2,262),(3,117),(4,57),(5,684),(6,807),(7,603)],
  [(0,512),(1,945),(2,482),(4,180),(6,222),(8,972)],
  [(0,681),(1,927),(2,390),(3,644),(4,719),(5,556),(6,793),(7,435),(8,526),(9,258)],
  [(0,84),(1,967),(2,323),(3,929),(4,268),(5,99),(6,177),(7,927),(8,449),(9,715),(10,939)],
  [(0,84),(1,967),(2,890),(3,295),(4,970),(5,853),(6,349),(7,170),(8,297),(9,557),(10,727),(11,887)]
]
private theorem uCols_chk_c0 : ((List.range 12).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 12) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [4, 5, 9, 11, 12]
private theorem topCheck_ok : checkTopListN 12 3 4 (9) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 12 3 4 (9) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 13 := by
  have := (checkTopListN_sound 12 3 4 (9) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 13) :
    columnWeight 12 3 4 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (9) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 12 3 4 (9) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 12 3 4 (9) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-6) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 13) :=
  topIndices Finset.univ 12 3 4 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (9)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 13)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def lRows : List (List (Nat × Nat)) := [
  [(0,1)],
  [(1,1)],
  [(1,3),(2,1)],
  [(0,3),(2,1001),(3,1)],
  [(1,5),(2,13),(3,41),(4,1)],
  [(0,5),(2,905),(3,177),(4,1001),(5,1)],
  [(1,7),(2,70),(3,541),(4,443),(5,299),(6,1)],
  [(0,7),(2,449),(3,216),(4,492),(5,630),(6,1001),(7,1)],
  [(1,9),(2,246),(3,105),(4,545),(5,631),(6,421),(7,552),(8,1)],
  [(0,9),(2,50),(3,666),(4,685),(5,42),(6,668),(7,611),(8,1001),(9,1)],
  [(1,11),(2,671),(3,920),(4,966),(5,446),(6,540),(7,81),(8,11),(9,1003),(10,1)],
  [(0,11),(2,686),(3,315),(4,344),(5,732),(6,725),(7,864),(8,921),(9,996),(10,580),(11,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 12) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 12 rs.i)) (intMod1009 (labelZ 3 rs.j))
        (tagModNat 12 rs.i) (tagModNat 3 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 12) : checkLRow i.val (lRows.getD i.val []) = true := by
  have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (i.val - 0) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 12) (Fin 13) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 12 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 12 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 12 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 12 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 12) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 13) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 13 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 12 3 4 1009 where
  n := 3
  N := 13
  R := 12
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
  W := 9
  hw := checkWeightLeN_sound 12 3 4 (9) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -6
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 3 (-6) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [953, 564, 516, 64, 54, 792, 225, 519, 605, 149, 188, 835, 1]
private theorem kernel0List_len : kernel0List.length = 13 := by decide +kernel
def kernel0 : Fin 13 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 12 3 colsList kernel0List (repSpecsList.drop 0 |>.take 12) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 12 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 12) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 12).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def poly0 : List Nat := [64, 0, 243, 0, 596, 0, 54, 0, 792]
def poly0Rev : List Nat := [792, 0, 54, 0, 596, 0, 243, 0, 64]
private theorem poly0_acc : topAccumN 3 4 colsList (-6) kernel0List topNat (List.replicate 9 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 8 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys0_G

#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys0_G.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys0_G.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys0_G.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys0_G.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK12L3D4.Sys0_G.value0_formula
