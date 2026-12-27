module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

/-! Frozen multi-system (19,4,5) codes="il"
(i: 20x21, l: 20x23):
full Need coverage, sparse Markowitz LU pivot checks, ALL kernel vectors verified,
and genuine projective composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK19L4D5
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
  ⟨8,0,0,by decide⟩,
  ⟨10,0,0,by decide⟩,
  ⟨12,0,0,by decide⟩,
  ⟨14,0,0,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨2,2,0,by decide⟩,
  ⟨4,2,0,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨4,1,1,by decide⟩,
  ⟨6,1,1,by decide⟩,
  ⟨0,0,2,by decide⟩,
  ⟨2,0,2,by decide⟩,
  ⟨4,0,2,by decide⟩,
  ⟨6,0,2,by decide⟩,
  ⟨8,0,2,by decide⟩,
  ⟨0,1,3,by decide⟩
]
theorem colsList_len : colsList.length = 21 := by decide +kernel
def cols (i : Fin 21) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨9,2,0,0,0,1,1⟩,
  ⟨9,3,0,0,0,1,1⟩,
  ⟨10,2,0,0,0,1,1⟩,
  ⟨10,3,0,0,0,1,1⟩,
  ⟨11,2,0,0,0,1,1⟩,
  ⟨11,3,0,0,0,1,1⟩,
  ⟨12,2,0,0,0,1,1⟩,
  ⟨12,3,0,0,0,1,1⟩,
  ⟨13,2,0,0,0,1,1⟩,
  ⟨13,3,0,0,0,1,1⟩,
  ⟨14,2,0,0,0,1,1⟩,
  ⟨14,3,0,0,0,1,1⟩,
  ⟨15,2,0,0,0,1,1⟩,
  ⟨15,3,0,0,0,1,1⟩,
  ⟨16,2,0,0,0,1,1⟩,
  ⟨16,3,0,0,0,1,1⟩,
  ⟨17,2,0,0,0,1,1⟩,
  ⟨17,3,0,0,0,1,1⟩,
  ⟨18,2,0,0,0,1,1⟩,
  ⟨18,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 20 := by decide +kernel
def repSpec (r : Fin 20) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 20) (Fin 21) ℤ :=
  fun r j => specEntry 19 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 19 then i else 19 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7, 0, 0, 8, 9, 0, 0, 10, 11, 0, 0, 12, 13, 0, 0, 14, 15, 0, 0, 16, 17, 0, 0, 18, 19]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 20 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 20, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 20 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 20, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 20 × ℚ) :=
  specComb 19 4 3 0 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 19 4 0 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 19 4 3 1 1 0 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 19 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 19 4 1 1 0 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 19 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 20) : ZMod 1009 := rowScaleSpec 19 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 20) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 20) (j : Fin 21) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 19 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 19 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 8, 2, 10, 4, 9, 6, 11, 1, 12, 3, 13, 5, 14, 7, 15, 16, 17, 18, 19]
theorem pivL_len : pivL.length = 20 := by decide +kernel
def freeL : List Nat := [20]
def invPivL : List Nat := [0, 8, 2, 10, 4, 12, 6, 14, 1, 5, 3, 7, 9, 11, 13, 15, 16, 17, 18, 19, 20]
theorem pivotMap_ok : checkPivotMap 21 20 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 20 ⊕ Fin 1 ≃ Fin 21 := pivotEquivOfLists 21 20 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
theorem rpermMap_ok : checkPermMap 20 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 20) := permOfLists 20 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,949)],
  [(0,949),(1,852)],
  [(2,49)],
  [(2,49),(3,515)],
  [(2,784),(4,486)],
  [(2,769),(3,381),(4,862),(5,473)],
  [(2,436),(4,13),(6,155)],
  [(0,346),(1,522),(2,727),(3,916),(4,42),(5,250),(6,752),(7,252)],
  [(2,769),(4,862),(6,60),(8,144)],
  [(2,256),(3,707),(4,550),(5,439),(6,903),(7,1007),(8,669),(9,341)],
  [(2,196),(4,327),(6,126),(8,986),(10,605)],
  [(2,15),(3,810),(4,439),(5,499),(6,428),(7,139),(8,678),(9,335),(10,761),(11,734)],
  [(2,109),(4,900),(6,98),(8,305),(10,486),(12,686)],
  [(2,60),(3,213),(4,823),(5,46),(6,385),(7,304),(8,246),(9,209),(10,993),(11,145),(12,589),(13,527)],
  [(2,735),(4,173),(6,460),(8,888),(10,443),(12,75),(14,250)],
  [(0,90),(1,142),(2,918),(3,843),(4,497),(5,829),(6,417),(7,763),(8,528),(9,94),(10,534),(11,34),(12,192),(13,765),(14,725),(15,478)],
  [(2,1005),(3,913),(4,286),(5,810),(6,596),(7,916),(8,468),(9,571),(10,361),(11,750),(12,75),(13,473),(14,743),(15,945),(16,857)],
  [(2,993),(3,625),(4,781),(5,582),(6,948),(7,8),(8,219),(9,506),(10,13),(11,161),(12,509),(13,900),(14,137),(15,223),(16,564),(17,794)],
  [(2,945),(3,482),(4,343),(5,160),(6,467),(7,479),(8,652),(9,736),(10,532),(11,29),(12,413),(13,311),(14,313),(15,749),(16,843),(17,648),(18,882)],
  [(2,753),(3,919),(4,263),(5,258),(6,254),(7,8),(8,256),(9,403),(10,655),(11,437),(12,934),(13,885),(14,845),(15,950),(16,936),(17,20),(18,786),(19,71)]
]
private theorem uCols_chk_c0 : ((List.range 20).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 20) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [7, 10, 14, 19, 20]
private theorem topCheck_ok : checkTopListN 19 4 5 (14) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 19 4 5 (14) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 21 := by
  have := (checkTopListN_sound 19 4 5 (14) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 21) :
    columnWeight 19 4 5 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (14) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 19 4 5 (14) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 19 4 5 (14) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-8) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 21) :=
  topIndices Finset.univ 19 4 5 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (14)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 21)) topNat_lt).toFinset := by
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
  [(0,1),(2,1)],
  [(0,982),(1,1),(2,982),(3,1)],
  [(0,1),(2,16),(4,1)],
  [(0,982),(1,1),(2,577),(3,16),(4,982),(5,1)],
  [(0,1),(2,81),(4,27),(5,911),(6,1)],
  [(0,982),(1,1),(2,840),(3,81),(4,280),(5,634),(6,982),(7,1)],
  [(0,1),(2,256),(4,272),(5,842),(6,615),(7,246),(8,1)],
  [(0,982),(1,1),(2,151),(3,256),(4,728),(5,493),(6,548),(7,761),(8,982),(9,1)],
  [(0,1),(2,625),(4,616),(5,722),(6,676),(7,633),(8,170),(9,961),(10,1)],
  [(0,982),(1,1),(2,278),(3,625),(4,521),(5,736),(6,919),(7,140),(8,455),(9,892),(10,982),(11,1)],
  [(0,1),(2,287),(4,939),(5,144),(6,521),(7,382),(8,340),(9,349),(10,418),(11,207),(12,1)],
  [(0,982),(1,1),(2,323),(3,287),(4,881),(5,253),(6,59),(7,806),(8,910),(9,682),(10,822),(11,962),(12,982),(13,1)],
  [(0,1),(2,383),(4,803),(5,867),(6,134),(7,83),(8,753),(9,676),(10,716),(11,250),(12,14),(13,535),(14,1)],
  [(0,982),(1,1),(2,758),(3,383),(4,517),(5,1003),(6,418),(7,501),(8,858),(9,843),(10,848),(11,403),(12,631),(13,333),(14,982),(15,1)],
  [(0,1),(2,60),(4,267),(5,322),(6,362),(7,855),(8,52),(9,465),(10,198),(11,718),(12,104),(13,406),(14,16),(15,136),(16,1)],
  [(0,982),(1,1),(2,398),(3,60),(4,863),(5,723),(6,316),(7,463),(8,614),(9,499),(10,708),(11,413),(12,219),(13,976),(14,577),(15,392),(16,521),(17,1)],
  [(0,1),(2,507),(4,741),(5,71),(6,297),(7,605),(8,649),(9,956),(10,983),(11,631),(12,546),(13,44),(14,135),(15,106),(16,931),(17,269),(18,1)],
  [(0,982),(1,1),(2,437),(3,507),(4,173),(5,641),(6,53),(7,186),(8,639),(9,227),(10,702),(11,867),(12,393),(13,725),(14,391),(15,467),(16,597),(17,53),(18,501),(19,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 20) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 8).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 8).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 20) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 20) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 20) (Fin 21) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 19 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 19 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 20) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 20) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 21) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 21 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 19 4 5 1009 where
  n := 3
  N := 21
  R := 20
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
  W := 14
  hw := checkWeightLeN_sound 19 4 5 (14) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -8
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 4 (-8) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [645, 735, 298, 217, 560, 312, 864, 682, 883, 713, 219, 295, 979, 824, 22, 776, 952, 722, 932, 399, 1]
private theorem kernel0List_len : kernel0List.length = 21 := by decide +kernel
def kernel0 : Fin 21 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 19 4 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def poly0 : List Nat := [125, 0, 894, 0, 0, 0, 110, 0, 682, 0, 219]
def poly0Rev : List Nat := [219, 0, 682, 0, 110, 0, 0, 0, 894, 0, 125]
private theorem poly0_acc : topAccumN 4 5 colsList (-8) kernel0List topNat (List.replicate 11 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 10 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys0_I

namespace Sys1_L
def colsList : List (Col 3) :=
  [
  ⟨0,1,0,by decide⟩,
  ⟨2,1,0,by decide⟩,
  ⟨4,1,0,by decide⟩,
  ⟨6,1,0,by decide⟩,
  ⟨8,1,0,by decide⟩,
  ⟨10,1,0,by decide⟩,
  ⟨0,3,0,by decide⟩,
  ⟨0,0,1,by decide⟩,
  ⟨2,0,1,by decide⟩,
  ⟨4,0,1,by decide⟩,
  ⟨6,0,1,by decide⟩,
  ⟨8,0,1,by decide⟩,
  ⟨10,0,1,by decide⟩,
  ⟨12,0,1,by decide⟩,
  ⟨0,2,1,by decide⟩,
  ⟨2,2,1,by decide⟩,
  ⟨0,1,2,by decide⟩,
  ⟨2,1,2,by decide⟩,
  ⟨4,1,2,by decide⟩,
  ⟨0,0,3,by decide⟩,
  ⟨2,0,3,by decide⟩,
  ⟨4,0,3,by decide⟩,
  ⟨6,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 23 := by decide +kernel
def cols (i : Fin 23) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨9,2,0,0,0,1,1⟩,
  ⟨9,3,0,0,0,1,1⟩,
  ⟨10,2,0,0,0,1,1⟩,
  ⟨10,3,0,0,0,1,1⟩,
  ⟨11,2,0,0,0,1,1⟩,
  ⟨11,3,0,0,0,1,1⟩,
  ⟨12,2,0,0,0,1,1⟩,
  ⟨12,3,0,0,0,1,1⟩,
  ⟨13,2,0,0,0,1,1⟩,
  ⟨13,3,0,0,0,1,1⟩,
  ⟨14,2,0,0,0,1,1⟩,
  ⟨14,3,0,0,0,1,1⟩,
  ⟨15,2,0,0,0,1,1⟩,
  ⟨15,3,0,0,0,1,1⟩,
  ⟨16,2,0,0,0,1,1⟩,
  ⟨16,3,0,0,0,1,1⟩,
  ⟨17,2,0,0,0,1,1⟩,
  ⟨17,3,0,0,0,1,1⟩,
  ⟨18,2,0,0,0,1,1⟩,
  ⟨18,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 20 := by decide +kernel
def repSpec (r : Fin 20) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 20) (Fin 23) ℤ :=
  fun r j => specEntry 19 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 19 then i else 19 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7, 0, 0, 8, 9, 0, 0, 10, 11, 0, 0, 12, 13, 0, 0, 14, 15, 0, 0, 16, 17, 0, 0, 18, 19]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 20 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 20, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 20 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 20, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 20 × ℚ) :=
  specComb 19 4 3 0 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 19 4 0 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 19 4 3 1 1 0 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 19 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 19 4 1 1 0 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 19 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 20) : ZMod 1009 := rowScaleSpec 19 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 20) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 20) (j : Fin 23) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 19 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 19 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 6, 2, 7, 4, 8, 1, 9, 5, 10, 3, 11, 12, 14, 13, 15, 16, 17, 18, 19]
theorem pivL_len : pivL.length = 20 := by decide +kernel
def freeL : List Nat := [20, 21, 22]
def invPivL : List Nat := [0, 6, 2, 10, 4, 8, 1, 3, 5, 7, 9, 11, 12, 14, 13, 15, 16, 17, 18, 19, 20, 21, 22]
theorem pivotMap_ok : checkPivotMap 23 20 3 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 20 ⊕ Fin 3 ≃ Fin 23 := pivotEquivOfLists 23 20 3 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
theorem rpermMap_ok : checkPermMap 20 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 20) := permOfLists 20 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,949)],
  [(0,949),(1,538)],
  [(2,49)],
  [(0,346),(1,870),(2,727),(3,854)],
  [(2,784),(4,486)],
  [(2,256),(3,842),(4,674),(5,120)],
  [(2,769),(4,862),(6,60)],
  [(2,15),(3,341),(4,935),(5,403),(6,185),(7,506)],
  [(2,109),(4,900),(6,98),(8,877)],
  [(2,60),(3,355),(4,789),(5,380),(6,849),(7,735),(8,215),(9,179)],
  [(2,196),(4,327),(6,126),(8,280),(10,260)],
  [(2,240),(3,411),(4,336),(5,979),(6,377),(7,633),(8,951),(9,834),(10,901),(11,370)],
  [(2,960),(3,635),(4,620),(5,305),(6,689),(7,461),(8,362),(9,292),(10,167),(11,904),(12,864)],
  [(0,346),(1,557),(2,727),(3,730),(4,370),(6,231),(8,928),(10,738),(12,845),(13,634)],
  [(2,813),(3,522),(4,986),(5,957),(6,965),(7,76),(8,700),(9,442),(10,392),(11,974),(12,768),(14,555)],
  [(2,256),(3,103),(4,975),(5,216),(6,600),(8,341),(10,616),(12,1008),(13,90),(14,675),(15,799)],
  [(0,90),(1,426),(2,918),(3,511),(4,323),(5,953),(6,932),(7,5),(8,1005),(9,50),(10,26),(11,676),(12,652),(13,747),(14,736),(15,261),(16,495)],
  [(2,1005),(3,721),(4,234),(5,777),(6,877),(7,695),(8,111),(9,404),(10,456),(11,517),(12,385),(13,779),(14,272),(15,780),(16,189),(17,935)],
  [(2,993),(3,866),(4,573),(5,179),(6,810),(7,836),(8,341),(9,595),(10,489),(11,108),(12,630),(13,988),(14,661),(15,642),(16,805),(17,848),(18,204)],
  [(0,490),(1,829),(2,251),(3,402),(4,901),(5,133),(6,980),(7,19),(8,563),(9,697),(10,258),(11,26),(12,974),(13,228),(14,482),(15,816),(16,292),(17,615),(18,616),(19,57)]
]
private theorem uCols_chk_c0 : ((List.range 20).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 20) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [5, 6, 13, 15, 18, 22]
private theorem topCheck_ok : checkTopListN 19 4 5 (15) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 19 4 5 (15) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 23 := by
  have := (checkTopListN_sound 19 4 5 (15) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 23) :
    columnWeight 19 4 5 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (15) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 19 4 5 (15) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 19 4 5 (15) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-9) (3) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 23) :=
  topIndices Finset.univ 19 4 5 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (15)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 23)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def lRows : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,928),(1,1)],
  [(0,1),(2,1)],
  [(0,928),(1,1),(2,928),(3,1)],
  [(0,1),(2,16),(3,182),(4,1)],
  [(0,928),(1,1),(2,722),(3,645),(4,928),(5,1)],
  [(0,1),(2,81),(3,888),(4,27),(5,344),(6,1)],
  [(0,928),(1,1),(2,502),(3,1),(4,840),(5,96),(6,928),(7,1)],
  [(0,1),(2,256),(3,874),(4,272),(5,657),(6,12),(7,437),(8,1)],
  [(0,928),(1,1),(2,453),(3,50),(4,166),(5,131),(6,37),(7,918),(8,928),(9,1)],
  [(0,1),(2,625),(3,251),(4,616),(5,380),(6,75),(7,269),(8,946),(9,940),(10,1)],
  [(0,928),(1,1),(2,834),(3,866),(4,554),(6,988),(7,478),(8,58),(9,325),(10,928),(11,1)],
  [(0,1),(2,287),(3,700),(4,939),(6,328),(7,147),(8,187),(9,523),(10,12),(11,476),(12,1)],
  [(0,928),(1,1),(2,969),(3,533),(4,625),(5,939),(6,675),(7,642),(8,997),(9,858),(10,37),(11,260),(12,9),(13,1)],
  [(0,1),(2,383),(3,984),(4,803),(5,226),(6,125),(7,590),(8,643),(9,610),(10,77),(11,456),(12,955),(13,373),(14,1)],
  [(0,928),(1,1),(2,256),(3,158),(4,542),(5,819),(6,974),(7,390),(8,385),(9,79),(10,826),(11,145),(12,523),(13,3),(14,9),(15,1)],
  [(0,1),(2,60),(3,669),(4,267),(5,117),(6,285),(7,152),(8,189),(9,276),(10,352),(11,925),(12,568),(13,215),(14,906),(15,167),(16,1)],
  [(0,928),(1,1),(2,185),(3,27),(4,571),(5,311),(6,122),(7,644),(8,835),(9,655),(10,749),(11,605),(12,67),(13,306),(14,82),(15,496),(16,361),(17,1)],
  [(0,1),(2,507),(3,183),(4,741),(5,270),(6,442),(7,585),(8,659),(9,278),(10,278),(11,271),(12,825),(13,220),(14,165),(15,808),(16,964),(17,534),(18,1)],
  [(0,928),(1,1),(2,302),(3,136),(4,519),(5,144),(6,522),(7,662),(8,98),(9,134),(10,689),(11,699),(12,362),(13,158),(14,476),(15,302),(16,823),(17,434),(18,124),(19,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 20) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 8).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 8).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 20) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 19 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 19 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 20) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 20) (Fin 23) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 19 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 19 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 19 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 19 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 20) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 20) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 23) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 23 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 19 4 5 1009 where
  n := 3
  N := 23
  R := 20
  free := 3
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
  W := 15
  hw := checkWeightLeN_sound 19 4 5 (15) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 3
  exponent_bounds := checkExpBoundsN_sound 4 (-9) (3) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [426, 958, 577, 779, 274, 982, 811, 1004, 778, 974, 566, 326, 497, 771, 471, 73, 616, 742, 298, 500, 1, 0, 0]
private theorem kernel0List_len : kernel0List.length = 23 := by decide +kernel
def kernel0 : Fin 23 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 19 4 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def kernel1List : List Nat := [91, 737, 16, 983, 999, 721, 48, 487, 404, 764, 909, 870, 222, 666, 3, 278, 540, 181, 580, 169, 0, 1, 0]
private theorem kernel1List_len : kernel1List.length = 23 := by decide +kernel
def kernel1 : Fin 23 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private theorem ker1_c0 : checkKernelSpecChunk 19 4 colsList kernel1List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c0 _ hmem)

def kernel2List : List Nat := [751, 438, 480, 901, 994, 905, 898, 860, 518, 113, 741, 459, 459, 928, 96, 482, 691, 835, 382, 376, 0, 0, 1]
private theorem kernel2List_len : kernel2List.length = 23 := by decide +kernel
def kernel2 : Fin 23 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private theorem ker2_c0 : checkKernelSpecChunk 19 4 colsList kernel2List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 19 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c0 _ hmem)

def poly0 : List Nat := [0, 0, 0, 0, 387, 0, 828, 0, 365, 0, 982, 0, 811]
def poly0Rev : List Nat := [811, 0, 982, 0, 365, 0, 828, 0, 387, 0, 0, 0, 0]
private theorem poly0_acc : topAccumN 4 5 colsList (-9) kernel0List topNat (List.replicate 13 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 12 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys1_L

def coverPolysRev : List (List Nat) := [Sys0_I.poly0Rev, Sys1_L.poly0Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_I.system.value Sys0_I.kernel0 1 0 ≠ 0 := by
  rw [Sys0_I.value0_formula, evalHomogFrom_one_zero Sys0_I.poly0 0 10 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 19 4 5 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Sys0_I.poly0_rev] at hne
      refine ⟨Sys0_I.system, Sys0_I.kernel0, Sys0_I.kernel0_ok, ?_⟩
      rw [Sys0_I.value0_formula, show 10 = Sys0_I.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_I.poly0 t]
    · rw [← Sys1_L.poly0_rev] at hne
      refine ⟨Sys1_L.system, Sys1_L.kernel0, Sys1_L.kernel0_ok, ?_⟩
      rw [Sys1_L.value0_formula, show 12 = Sys1_L.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys1_L.poly0 t]
  · exact ⟨Sys0_I.system, Sys0_I.kernel0, Sys0_I.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 19) (centeredLabels 4) F G).card ≤ 1)
    (hD : G.M = 5 * F.M) : False :=
  no_centered_of_projective_exclusion 19 4 5 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK19L4D5

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys0_I.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys0_I.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys0_I.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys0_I.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys0_I.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys1_L.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys1_L.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys1_L.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys1_L.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys1_L.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys1_L.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.Sys1_L.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D5.no_centered
