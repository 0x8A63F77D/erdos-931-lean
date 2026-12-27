module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

/-! Frozen multi-system (10,5,2) codes="ig"
(i: 15x16, g: 15x20):
full Need coverage, sparse Markowitz LU pivot checks, ALL kernel vectors verified,
and genuine projective composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK10L5D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

namespace Sys0_I
def colsList : List (Col 3) :=
  [
  ⟨0,0,0,by decide⟩,
  ⟨2,0,0,by decide⟩,
  ⟨4,0,0,by decide⟩,
  ⟨6,0,0,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨2,2,0,by decide⟩,
  ⟨1,0,1,by decide⟩,
  ⟨3,0,1,by decide⟩,
  ⟨5,0,1,by decide⟩,
  ⟨1,2,1,by decide⟩,
  ⟨0,0,2,by decide⟩,
  ⟨2,0,2,by decide⟩,
  ⟨4,0,2,by decide⟩,
  ⟨0,2,2,by decide⟩,
  ⟨1,0,3,by decide⟩,
  ⟨3,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 16 := by decide +kernel
def cols (i : Fin 16) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨5,2,0,0,0,1,1⟩,
  ⟨5,3,0,0,0,1,1⟩,
  ⟨5,4,0,0,0,1,1⟩,
  ⟨6,2,0,0,0,1,1⟩,
  ⟨6,3,0,0,0,1,1⟩,
  ⟨6,4,0,0,0,1,1⟩,
  ⟨7,2,0,0,0,1,1⟩,
  ⟨7,3,0,0,0,1,1⟩,
  ⟨7,4,0,0,0,1,1⟩,
  ⟨8,2,0,0,0,1,1⟩,
  ⟨8,3,0,0,0,1,1⟩,
  ⟨8,4,0,0,0,1,1⟩,
  ⟨9,2,0,0,0,1,1⟩,
  ⟨9,3,0,0,0,1,1⟩,
  ⟨9,4,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 15 := by decide +kernel
def repSpec (r : Fin 15) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 15) (Fin 16) ℤ :=
  fun r j => specEntry 10 5 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 10 then i else 10 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 5 then j else 5 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 0, 0, 6, 7, 8, 0, 0, 9, 10, 11, 0, 0, 12, 13, 14]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 5 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 15 :=
  ⟨(collapsedBaseTable.getD (((ri * 5 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 15, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 15 :=
  let base := groupBaseTable.getD (((a.i * 5 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 15, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 15 × ℚ) :=
  specComb 10 5 3 0 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 10 5 0 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 10 5 3 1 1 0 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 10 5 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 10 5 1 1 0 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 10 ∧ rs.j < 5 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 15) : ZMod 1009 := rowScaleSpec 10 5 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 15) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 15) (j : Fin 16) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 10 (repSpec r).i)) (intMod1009 (labelZ 5 (repSpec r).j))
        (tagModNat 10 (repSpec r).i) (tagModNat 5 (repSpec r).j)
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

def pivL : List Nat := [4, 5, 9, 13, 7, 1, 0, 3, 8, 2, 10, 11, 12, 6, 14]
theorem pivL_len : pivL.length = 15 := by decide +kernel
def freeL : List Nat := [15]
def invPivL : List Nat := [6, 5, 9, 7, 0, 1, 13, 4, 8, 2, 10, 11, 12, 3, 14, 15]
theorem pivotMap_ok : checkPivotMap 16 15 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 15 ⊕ Fin 1 ≃ Fin 16 := pivotEquivOfLists 16 15 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [1, 4, 7, 10, 13, 5, 6, 2, 8, 9, 3, 11, 12, 0, 14]
def invRpermL : List Nat := [13, 0, 7, 10, 1, 5, 6, 2, 8, 9, 3, 11, 12, 4, 14]
theorem rpermMap_ok : checkPermMap 15 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 15) := permOfLists 15 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,628)],
  [(0,628),(1,988)],
  [(0,969),(1,220),(2,698)],
  [(0,928),(1,151),(2,906),(3,246)],
  [(0,999),(1,415),(2,444),(3,14),(4,646)],
  [(0,157),(1,247),(5,884)],
  [(0,157),(5,883),(6,909)],
  [(0,157),(1,279),(2,261),(3,848),(4,63),(5,818),(6,640),(7,690)],
  [(0,999),(1,628),(2,750),(3,761),(4,863),(5,5),(6,461),(7,843),(8,215)],
  [(0,157),(1,452),(2,757),(3,254),(4,869),(5,8),(6,470),(7,726),(8,162),(9,606)],
  [(0,232),(1,290),(2,731),(3,566),(5,210),(6,636),(7,851),(8,547),(9,961),(10,220)],
  [(0,232),(1,430),(2,916),(3,285),(4,750),(5,525),(6,632),(7,586),(8,690),(9,130),(10,783),(11,699)],
  [(0,232),(1,681),(2,153),(3,460),(4,408),(5,63),(6,535),(7,553),(8,980),(9,433),(10,52),(11,268),(12,164)],
  [(0,999),(1,55),(2,679),(5,867),(6,623),(7,668),(8,279),(9,853),(10,494),(11,435),(12,179),(13,814)],
  [(0,268),(1,550),(2,544),(3,721),(4,942),(5,929),(6,982),(7,963),(8,91),(9,357),(10,637),(11,346),(12,901),(13,760),(14,133)]
]
private theorem uCols_chk_c0 : ((List.range 15).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 15) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [3, 5, 8, 9, 12, 13, 15]
private theorem topCheck_ok : checkTopListN 10 5 2 (6) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 10 5 2 (6) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 16 := by
  have := (checkTopListN_sound 10 5 2 (6) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 16) :
    columnWeight 10 5 2 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (6) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 10 5 2 (6) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 10 5 2 (6) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 5 (-12) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 16) :=
  topIndices Finset.univ 10 5 2 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (6)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 16)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def lRows : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,1),(1,1)],
  [(0,1),(1,3),(2,1)],
  [(0,1),(1,6),(2,1007),(3,1)],
  [(0,1),(1,10),(2,36),(3,77),(4,1)],
  [(0,753),(1,753),(2,415),(3,361),(4,471),(5,1)],
  [(4,157),(5,241),(6,1)],
  [(0,753),(2,132),(3,370),(4,22),(5,897),(6,324),(7,1)],
  [(0,753),(1,241),(2,36),(3,639),(4,911),(5,227),(6,361),(7,195),(8,1)],
  [(4,545),(5,432),(6,507),(7,988),(8,686),(9,1)],
  [(4,750),(5,450),(7,121),(8,933),(9,506),(10,1)],
  [(0,753),(1,482),(2,693),(3,717),(4,790),(5,566),(6,398),(7,170),(8,282),(9,637),(10,65),(11,1)],
  [(4,174),(5,14),(6,509),(7,675),(8,498),(9,361),(10,530),(11,105),(12,1)],
  [(4,841),(5,50),(6,504),(7,509),(8,776),(9,174),(10,439),(11,868),(12,545),(13,1)],
  [(0,753),(1,467),(2,221),(3,623),(4,267),(5,9),(6,111),(8,671),(9,66),(10,326),(11,47),(12,933),(13,634),(14,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 15) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 10 rs.i)) (intMod1009 (labelZ 5 rs.j))
        (tagModNat 10 rs.i) (tagModNat 5 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 3).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 3).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 15) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 10 rs.i)) (intMod1009 (labelZ 5 rs.j))
        (tagModNat 10 rs.i) (tagModNat 5 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 15) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 15) (Fin 16) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 10 (repSpec r).i)) (intMod1009 (labelZ 5 (repSpec r).j))
      (tagModNat 10 (repSpec r).i) (tagModNat 5 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 10 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 5 (repSpec (rperm i)).j))
      (tagModNat 10 (repSpec (rperm i)).i)
      (tagModNat 5 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 15) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 15) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 16) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 16 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 10 5 2 1009 where
  n := 3
  N := 16
  R := 15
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
  W := 6
  hw := checkWeightLeN_sound 10 5 2 (6) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -12
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 5 (-12) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [652, 763, 815, 560, 31, 714, 695, 392, 710, 347, 614, 171, 809, 855, 424, 1]
private theorem kernel0List_len : kernel0List.length = 16 := by decide +kernel
def kernel0 : Fin 16 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 10 5 colsList kernel0List (repSpecsList.drop 0 |>.take 15) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 10 5 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 15) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 15).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def poly0 : List Nat := [8, 0, 0, 0, 209, 0, 393, 0, 411, 0, 694, 0, 560, 0, 714]
def poly0Rev : List Nat := [714, 0, 560, 0, 694, 0, 411, 0, 393, 0, 209, 0, 0, 0, 8]
private theorem poly0_acc : topAccumN 5 2 colsList (-12) kernel0List topNat (List.replicate 15 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys0_I

namespace Sys1_G
def colsList : List (Col 3) :=
  [
  ⟨1,0,0,by decide⟩,
  ⟨3,0,0,by decide⟩,
  ⟨5,0,0,by decide⟩,
  ⟨7,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨3,2,0,by decide⟩,
  ⟨0,0,1,by decide⟩,
  ⟨2,0,1,by decide⟩,
  ⟨4,0,1,by decide⟩,
  ⟨6,0,1,by decide⟩,
  ⟨0,2,1,by decide⟩,
  ⟨2,2,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨5,0,2,by decide⟩,
  ⟨1,2,2,by decide⟩,
  ⟨0,0,3,by decide⟩,
  ⟨2,0,3,by decide⟩,
  ⟨4,0,3,by decide⟩,
  ⟨0,2,3,by decide⟩
]
theorem colsList_len : colsList.length = 20 := by decide +kernel
def cols (i : Fin 20) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨5,2,0,0,0,1,1⟩,
  ⟨5,3,0,0,0,1,1⟩,
  ⟨5,4,0,0,0,1,1⟩,
  ⟨6,2,0,0,0,1,1⟩,
  ⟨6,3,0,0,0,1,1⟩,
  ⟨6,4,0,0,0,1,1⟩,
  ⟨7,2,0,0,0,1,1⟩,
  ⟨7,3,0,0,0,1,1⟩,
  ⟨7,4,0,0,0,1,1⟩,
  ⟨8,2,0,0,0,1,1⟩,
  ⟨8,3,0,0,0,1,1⟩,
  ⟨8,4,0,0,0,1,1⟩,
  ⟨9,2,0,0,0,1,1⟩,
  ⟨9,3,0,0,0,1,1⟩,
  ⟨9,4,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 15 := by decide +kernel
def repSpec (r : Fin 15) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 15) (Fin 20) ℤ :=
  fun r j => specEntry 10 5 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 10 then i else 10 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 5 then j else 5 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 0, 0, 6, 7, 8, 0, 0, 9, 10, 11, 0, 0, 12, 13, 14]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 5 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 15 :=
  ⟨(collapsedBaseTable.getD (((ri * 5 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 15, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 15 :=
  let base := groupBaseTable.getD (((a.i * 5 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 15, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 15 × ℚ) :=
  specComb 10 5 3 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 10 5 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 10 5 3 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 10 5 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 10 5 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 10 ∧ rs.j < 5 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 15) : ZMod 1009 := rowScaleSpec 10 5 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 15) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 15) (j : Fin 20) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 10 (repSpec r).i)) (intMod1009 (labelZ 5 (repSpec r).j))
        (tagModNat 10 (repSpec r).i) (tagModNat 5 (repSpec r).j)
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

def pivL : List Nat := [4, 5, 10, 11, 8, 1, 0, 7, 6, 9, 2, 3, 12, 13, 14]
theorem pivL_len : pivL.length = 15 := by decide +kernel
def freeL : List Nat := [15, 16, 17, 18, 19]
def invPivL : List Nat := [6, 5, 10, 11, 0, 1, 8, 7, 4, 9, 2, 3, 12, 13, 14, 15, 16, 17, 18, 19]
theorem pivotMap_ok : checkPivotMap 20 15 5 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 15 ⊕ Fin 5 ≃ Fin 20 := pivotEquivOfLists 20 15 5 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [1, 4, 7, 10, 13, 5, 6, 2, 8, 9, 3, 11, 12, 0, 14]
def invRpermL : List Nat := [13, 0, 7, 10, 1, 5, 6, 2, 8, 9, 3, 11, 12, 4, 14]
theorem rpermMap_ok : checkPermMap 15 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 15) := permOfLists 15 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,628)],
  [(0,628),(1,946)],
  [(0,969),(1,180),(2,169)],
  [(0,969),(1,660),(2,463),(3,401)],
  [(0,999),(1,236),(2,202),(3,541),(4,450)],
  [(0,157),(1,741),(5,634)],
  [(0,157),(5,631),(6,509)],
  [(0,999),(1,165),(2,368),(3,857),(5,583),(6,88),(7,668)],
  [(0,999),(1,45),(2,799),(5,289),(6,162),(7,839),(8,443)],
  [(0,999),(1,875),(2,723),(3,444),(4,445),(5,436),(6,214),(7,956),(8,296),(9,101)],
  [(0,157),(1,347),(2,758),(3,763),(4,592),(5,336),(6,206),(7,769),(8,426),(9,674),(10,56)],
  [(0,157),(1,837),(2,296),(3,681),(4,704),(5,505),(6,475),(7,651),(8,728),(9,804),(10,685),(11,408)],
  [(0,232),(1,870),(2,628),(3,544),(4,941),(5,795),(6,261),(7,670),(8,613),(9,352),(10,785),(11,452),(12,890)],
  [(0,232),(1,281),(2,544),(3,191),(4,184),(5,529),(6,439),(7,914),(8,535),(9,971),(10,637),(11,112),(12,719),(13,737)],
  [(0,232),(1,25),(2,765),(3,557),(4,686),(5,915),(6,325),(7,362),(8,963),(9,900),(10,31),(11,824),(12,993),(13,751),(14,163)]
]
private theorem uCols_chk_c0 : ((List.range 15).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 15) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [3, 5, 9, 11, 14, 15, 18, 19]
private theorem topCheck_ok : checkTopListN 10 5 2 (7) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 10 5 2 (7) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 20 := by
  have := (checkTopListN_sound 10 5 2 (7) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 20) :
    columnWeight 10 5 2 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (7) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 10 5 2 (7) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 10 5 2 (7) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 5 (-12) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 20) :=
  topIndices Finset.univ 10 5 2 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (7)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 20)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def lRows : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,3),(1,1)],
  [(0,5),(1,5),(2,1)],
  [(0,7),(1,14),(2,2),(3,1)],
  [(0,9),(1,30),(2,12),(3,998),(4,1)],
  [(0,241),(1,753),(2,842),(3,586),(4,930),(5,1)],
  [(4,813),(5,738),(6,1)],
  [(0,753),(2,784),(3,326),(4,721),(5,299),(6,872),(7,1)],
  [(0,738),(1,738),(2,470),(3,679),(4,432),(5,42),(6,361),(7,604),(8,1)],
  [(4,185),(5,1008),(6,508),(7,561),(8,417),(9,1)],
  [(4,203),(5,450),(7,710),(8,7),(9,790),(10,1)],
  [(0,226),(1,452),(2,620),(3,894),(4,1003),(5,648),(6,759),(7,62),(8,249),(9,945),(10,114),(11,1)],
  [(4,109),(5,42),(6,109),(7,446),(8,401),(9,630),(10,25),(11,444),(12,1)],
  [(4,862),(5,353),(6,908),(7,659),(8,778),(9,395),(10,172),(11,599),(12,39),(13,1)],
  [(0,723),(1,392),(2,866),(3,560),(4,511),(5,27),(6,1007),(7,557),(8,322),(9,704),(10,639),(11,1008),(12,1008),(13,939),(14,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 15) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 10 rs.i)) (intMod1009 (labelZ 5 rs.j))
        (tagModNat 10 rs.i) (tagModNat 5 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 3).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 3).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 15) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 10 rs.i)) (intMod1009 (labelZ 5 rs.j))
        (tagModNat 10 rs.i) (tagModNat 5 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 15) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 15) (Fin 20) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 10 (repSpec r).i)) (intMod1009 (labelZ 5 (repSpec r).j))
      (tagModNat 10 (repSpec r).i) (tagModNat 5 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 10 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 5 (repSpec (rperm i)).j))
      (tagModNat 10 (repSpec (rperm i)).i)
      (tagModNat 5 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 15) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 15) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 20) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 20 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 10 5 2 1009 where
  n := 3
  N := 20
  R := 15
  free := 5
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
  W := 7
  hw := checkWeightLeN_sound 10 5 2 (7) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -12
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 5 (-12) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [304, 834, 87, 714, 717, 29, 917, 902, 27, 318, 967, 947, 836, 850, 512, 1, 0, 0, 0, 0]
private theorem kernel0List_len : kernel0List.length = 20 := by decide +kernel
def kernel0 : Fin 20 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 10 5 colsList kernel0List (repSpecsList.drop 0 |>.take 15) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 10 5 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 15) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 15).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def kernel1List : List Nat := [530, 462, 936, 935, 611, 172, 666, 45, 971, 544, 317, 74, 582, 37, 5, 0, 1, 0, 0, 0]
private theorem kernel1List_len : kernel1List.length = 20 := by decide +kernel
def kernel1 : Fin 20 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private theorem ker1_c0 : checkKernelSpecChunk 10 5 colsList kernel1List (repSpecsList.drop 0 |>.take 15) = true := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 10 5 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 15) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 15).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c0 _ hmem)

def kernel2List : List Nat := [417, 155, 353, 217, 841, 876, 338, 28, 297, 620, 357, 864, 199, 703, 518, 0, 0, 1, 0, 0]
private theorem kernel2List_len : kernel2List.length = 20 := by decide +kernel
def kernel2 : Fin 20 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private theorem ker2_c0 : checkKernelSpecChunk 10 5 colsList kernel2List (repSpecsList.drop 0 |>.take 15) = true := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 10 5 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 15) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 15).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c0 _ hmem)

def kernel3List : List Nat := [821, 921, 756, 346, 61, 23, 933, 597, 711, 710, 577, 820, 586, 493, 276, 0, 0, 0, 1, 0]
private theorem kernel3List_len : kernel3List.length = 20 := by decide +kernel
def kernel3 : Fin 20 → ZMod 1009 := fun i => (kernel3List.getD i.val 0 : ZMod 1009)
private theorem ker3_c0 : checkKernelSpecChunk 10 5 colsList kernel3List (repSpecsList.drop 0 |>.take 15) = true := by decide +kernel
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelSpec 10 5 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel3List kernel3List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 15) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 15).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker3_c0 _ hmem)

def kernel4List : List Nat := [727, 67, 204, 538, 630, 937, 727, 565, 933, 955, 621, 168, 485, 894, 306, 0, 0, 0, 0, 1]
private theorem kernel4List_len : kernel4List.length = 20 := by decide +kernel
def kernel4 : Fin 20 → ZMod 1009 := fun i => (kernel4List.getD i.val 0 : ZMod 1009)
private theorem ker4_c0 : checkKernelSpecChunk 10 5 colsList kernel4List (repSpecsList.drop 0 |>.take 15) = true := by decide +kernel
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelSpec 10 5 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel4List kernel4List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 15) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 15).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker4_c0 _ hmem)

def poly3 : List Nat := [8, 0, 0, 0, 95, 0, 0, 0, 411, 0, 631, 0, 346, 0, 23]
def poly3Rev : List Nat := [23, 0, 346, 0, 631, 0, 411, 0, 0, 0, 95, 0, 0, 0, 8]
private theorem poly3_acc : topAccumN 5 2 colsList (-12) kernel3List topNat (List.replicate 15 0) = poly3 := by decide +kernel
theorem poly3_rev : poly3.reverse = poly3Rev := by decide +kernel
theorem value3_formula (a b : ZMod 1009) : system.value kernel3 a b = evalHomogFrom poly3 0 14 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel3List poly3 poly3_acc a b

end Sys1_G

def coverPolysRev : List (List Nat) := [Sys1_G.poly3Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_I.system.value Sys0_I.kernel0 1 0 ≠ 0 := by
  rw [Sys0_I.value0_formula, evalHomogFrom_one_zero Sys0_I.poly0 0 14 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 10 5 2 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    rw [show p = Sys1_G.poly3Rev by simpa [coverPolysRev] using hp, ← Sys1_G.poly3_rev] at hne
    refine ⟨Sys1_G.system, Sys1_G.kernel3, Sys1_G.kernel3_ok, ?_⟩
    rw [Sys1_G.value3_formula, show 14 = Sys1_G.poly3.length - 1 by decide]
    rwa [← evalHornerRev_sound Sys1_G.poly3 t]
  · exact ⟨Sys0_I.system, Sys0_I.kernel0, Sys0_I.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 10) (centeredLabels 5) F G).card ≤ 1)
    (hD : G.M = 2 * F.M) : False :=
  no_centered_of_projective_exclusion 10 5 2 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK10L5D2

#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys0_I.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys0_I.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys0_I.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys0_I.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys0_I.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.Sys1_G.value3_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK10L5D2.no_centered
