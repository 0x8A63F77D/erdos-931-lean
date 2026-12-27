module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

/-! Frozen multi-system (17,4,5) codes="lg"
(l: 18x19, g: 16x17):
full Need coverage, sparse Markowitz LU pivot checks, ALL kernel vectors verified,
and genuine projective composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK17L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

namespace Sys0_L
def colsList : List (Col 3) :=
  [
  ⟨0,1,0,by decide⟩,
  ⟨2,1,0,by decide⟩,
  ⟨4,1,0,by decide⟩,
  ⟨6,1,0,by decide⟩,
  ⟨0,0,1,by decide⟩,
  ⟨2,0,1,by decide⟩,
  ⟨4,0,1,by decide⟩,
  ⟨6,0,1,by decide⟩,
  ⟨8,0,1,by decide⟩,
  ⟨10,0,1,by decide⟩,
  ⟨0,2,1,by decide⟩,
  ⟨0,1,2,by decide⟩,
  ⟨2,1,2,by decide⟩,
  ⟨4,1,2,by decide⟩,
  ⟨0,0,3,by decide⟩,
  ⟨2,0,3,by decide⟩,
  ⟨4,0,3,by decide⟩,
  ⟨6,0,3,by decide⟩,
  ⟨8,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 19 := by decide +kernel
def cols (i : Fin 19) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨8,2,0,0,0,1,1⟩,
  ⟨8,3,0,0,0,1,1⟩,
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
  ⟨16,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 18 := by decide +kernel
def repSpec (r : Fin 18) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 18) (Fin 19) ℤ :=
  fun r j => specEntry 17 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 17 then i else 17 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7, 0, 0, 8, 9, 0, 0, 10, 11, 0, 0, 12, 13, 0, 0, 14, 15, 0, 0, 16, 17]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 18 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 18, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 18 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 18, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 18 × ℚ) :=
  specComb 17 4 3 0 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 17 4 0 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 17 4 3 1 1 0 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 17 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 17 4 1 1 0 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 17 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 18) : ZMod 1009 := rowScaleSpec 17 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 18) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 18) (j : Fin 19) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 17 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 17 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 4, 2, 15, 1, 5, 6, 7, 8, 10, 9, 11, 12, 13, 3, 14, 16, 17]
theorem pivL_len : pivL.length = 18 := by decide +kernel
def freeL : List Nat := [18]
def invPivL : List Nat := [0, 4, 2, 14, 1, 5, 6, 7, 8, 10, 9, 11, 12, 13, 15, 3, 16, 17, 18]
theorem pivotMap_ok : checkPivotMap 19 18 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 18 ⊕ Fin 1 ≃ Fin 19 := pivotEquivOfLists 19 18 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
theorem rpermMap_ok : checkPermMap 18 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 18) := permOfLists 18 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,949)],
  [(0,628),(1,16)],
  [(2,49)],
  [(2,721),(3,600)],
  [(2,769),(4,862)],
  [(2,201),(3,937),(4,913),(5,166)],
  [(2,804),(3,721),(4,824),(5,412),(6,235)],
  [(2,189),(3,866),(4,426),(5,643),(6,271),(7,977)],
  [(2,756),(3,437),(4,180),(5,618),(6,448),(7,226),(8,194)],
  [(0,628),(1,836),(2,664),(4,1006),(6,800),(7,803),(8,398),(9,133)],
  [(2,1006),(3,739),(4,552),(5,469),(6,914),(7,411),(8,73),(10,45)],
  [(0,759),(1,162),(2,423),(3,608),(4,456),(5,202),(6,572),(7,538),(8,912),(9,816),(10,53),(11,716)],
  [(2,374),(3,694),(4,259),(5,571),(6,831),(7,930),(8,485),(9,488),(10,19),(11,949),(12,552)],
  [(2,487),(3,758),(4,175),(5,832),(6,802),(7,629),(8,1004),(9,975),(10,1002),(11,441),(12,136),(13,102)],
  [(2,196),(4,327),(6,939),(7,800),(8,86),(9,705),(10,226),(11,136),(12,730),(13,62),(14,852)],
  [(0,935),(1,995),(2,537),(3,891),(4,188),(5,55),(6,988),(7,427),(8,893),(9,832),(10,442),(11,37),(12,486),(13,123),(14,81),(15,253)],
  [(2,866),(3,382),(4,105),(5,538),(6,100),(7,901),(8,189),(9,882),(10,172),(11,311),(12,284),(13,894),(14,388),(15,740),(16,853)],
  [(2,437),(3,519),(4,82),(5,670),(6,706),(7,790),(8,4),(9,257),(10,246),(11,608),(12,474),(13,261),(14,284),(15,843),(16,316),(17,694)]
]
private theorem uCols_chk_c0 : ((List.range 18).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 18) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [3, 9, 10, 13, 18]
private theorem topCheck_ok : checkTopListN 17 4 5 (11) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 17 4 5 (11) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 19 := by
  have := (checkTopListN_sound 17 4 5 (11) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 19) :
    columnWeight 17 4 5 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (11) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 17 4 5 (11) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 17 4 5 (11) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-9) (1) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 19) :=
  topIndices Finset.univ 17 4 5 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (11)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 19)) topNat_lt).toFinset := by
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
  [(0,1),(1,831),(2,1)],
  [(0,928),(1,417),(2,928),(3,1)],
  [(0,1),(1,195),(2,16),(3,780),(4,1)],
  [(0,928),(1,747),(2,722),(3,796),(4,928),(5,1)],
  [(0,1),(1,246),(2,81),(3,768),(4,6),(5,663),(6,1)],
  [(0,928),(1,197),(2,502),(3,849),(4,523),(5,984),(6,507),(7,1)],
  [(0,1),(1,941),(2,256),(3,511),(4,20),(5,609),(6,131),(7,722),(8,1)],
  [(0,928),(1,398),(2,453),(3,767),(4,398),(5,965),(6,192),(7,363),(8,9),(9,1)],
  [(0,1),(1,874),(2,625),(3,75),(4,50),(5,29),(6,856),(7,376),(8,472),(9,709),(10,1)],
  [(0,928),(1,804),(2,834),(3,700),(4,995),(5,243),(6,757),(7,572),(8,212),(9,420),(10,9),(11,1)],
  [(0,1),(1,828),(2,287),(3,132),(4,105),(5,982),(6,380),(7,432),(8,819),(9,3),(10,953),(11,408),(12,1)],
  [(0,928),(1,390),(2,969),(3,419),(4,576),(5,593),(6,155),(7,820),(8,308),(9,958),(10,505),(11,988),(12,235),(13,1)],
  [(0,1),(1,141),(2,383),(3,202),(4,196),(5,316),(6,489),(7,320),(8,833),(9,91),(10,677),(11,619),(12,106),(13,59),(14,1)],
  [(0,928),(1,261),(2,256),(3,585),(4,268),(5,585),(6,695),(7,656),(8,434),(9,233),(10,39),(11,543),(12,957),(13,144),(14,24),(15,1)],
  [(0,1),(1,356),(2,60),(3,949),(4,336),(5,743),(6,297),(7,868),(8,490),(9,976),(10,644),(11,933),(12,843),(13,904),(14,41),(15,895),(16,1)],
  [(0,928),(1,178),(2,185),(4,27),(5,506),(6,970),(7,2),(8,374),(9,954),(10,751),(11,547),(12,298),(13,618),(15,882),(16,700),(17,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 18) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 17 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 17 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 6).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 6).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 18) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 17 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 17 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 18) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 18) (Fin 19) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 17 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 17 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 17 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 17 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 18) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 18) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 19) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 19 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 17 4 5 1009 where
  n := 3
  N := 19
  R := 18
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
  W := 11
  hw := checkWeightLeN_sound 17 4 5 (11) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 1
  exponent_bounds := checkExpBoundsN_sound 4 (-9) (1) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [311, 915, 9, 828, 889, 149, 282, 352, 873, 67, 134, 609, 833, 120, 209, 120, 202, 510, 1]
private theorem kernel0List_len : kernel0List.length = 19 := by decide +kernel
def kernel0 : Fin 19 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 17 4 colsList kernel0List (repSpecsList.drop 0 |>.take 18) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 17 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 18) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 18).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def poly0 : List Nat := [125, 0, 0, 0, 982, 0, 335, 0, 670, 0, 828]
def poly0Rev : List Nat := [828, 0, 670, 0, 335, 0, 982, 0, 0, 0, 125]
private theorem poly0_acc : topAccumN 4 5 colsList (-9) kernel0List topNat (List.replicate 11 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 10 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys0_L

namespace Sys1_G
def colsList : List (Col 3) :=
  [
  ⟨1,0,0,by decide⟩,
  ⟨3,0,0,by decide⟩,
  ⟨5,0,0,by decide⟩,
  ⟨7,0,0,by decide⟩,
  ⟨9,0,0,by decide⟩,
  ⟨11,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨3,1,1,by decide⟩,
  ⟨5,1,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨5,0,2,by decide⟩,
  ⟨7,0,2,by decide⟩,
  ⟨9,0,2,by decide⟩,
  ⟨1,1,3,by decide⟩,
  ⟨3,1,3,by decide⟩
]
theorem colsList_len : colsList.length = 17 := by decide +kernel
def cols (i : Fin 17) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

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
  ⟨16,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 16 := by decide +kernel
def repSpec (r : Fin 16) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 16) (Fin 17) ℤ :=
  fun r j => specEntry 17 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 17 then i else 17 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7, 0, 0, 8, 9, 0, 0, 10, 11, 0, 0, 12, 13, 0, 0, 14, 15]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 16 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 16, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 16 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 16, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 16 × ℚ) :=
  specComb 17 4 3 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 17 4 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 17 4 3 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 17 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 17 4 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 17 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 16) : ZMod 1009 := rowScaleSpec 17 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 16) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 16) (j : Fin 17) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 17 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 17 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 6, 2, 7, 4, 8, 1, 9, 5, 10, 3, 11, 12, 13, 14, 15]
theorem pivL_len : pivL.length = 16 := by decide +kernel
def freeL : List Nat := [16]
def invPivL : List Nat := [0, 6, 2, 10, 4, 8, 1, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16]
theorem pivotMap_ok : checkPivotMap 17 16 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 16 ⊕ Fin 1 ≃ Fin 17 := pivotEquivOfLists 17 16 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem rpermMap_ok : checkPermMap 16 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 16) := permOfLists 16 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,889)],
  [(0,889),(1,695)],
  [(0,98),(2,922)],
  [(0,605),(1,382),(2,665),(3,595)],
  [(0,559),(2,552),(4,622)],
  [(0,402),(1,519),(2,944),(3,526),(4,778),(5,643)],
  [(0,529),(2,147),(4,421),(6,266)],
  [(0,599),(1,58),(2,536),(3,692),(4,864),(5,242),(6,752),(7,248)],
  [(0,218),(2,50),(4,544),(6,522),(8,709)],
  [(0,187),(1,452),(2,554),(3,179),(4,220),(5,121),(6,598),(7,790),(8,594),(9,270)],
  [(0,392),(2,960),(4,888),(6,377),(8,668),(10,91)],
  [(0,748),(1,799),(2,235),(3,595),(4,781),(5,530),(6,131),(7,311),(8,981),(9,64),(10,877),(11,973)],
  [(0,974),(1,169),(2,523),(3,444),(4,502),(5,142),(6,105),(7,724),(8,231),(9,573),(10,366),(11,129),(12,95)],
  [(0,869),(1,676),(2,465),(3,61),(4,381),(5,368),(6,817),(7,888),(8,742),(9,406),(10,121),(11,204),(12,412),(13,24)],
  [(0,449),(1,686),(2,44),(3,47),(4,466),(5,320),(6,16),(7,913),(8,326),(9,850),(10,689),(11,319),(12,507),(13,890),(14,46)],
  [(0,865),(1,725),(2,101),(3,3),(4,393),(5,703),(6,231),(7,776),(8,509),(9,977),(10,198),(11,212),(12,499),(13,421),(14,976),(15,433)]
]
private theorem uCols_chk_c0 : ((List.range 16).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 16) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [5, 6, 9, 14, 16]
private theorem topCheck_ok : checkTopListN 17 4 5 (11) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 17 4 5 (11) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 17 := by
  have := (checkTopListN_sound 17 4 5 (11) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 17) :
    columnWeight 17 4 5 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (11) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 17 4 5 (11) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 17 4 5 (11) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-8) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 17) :=
  topIndices Finset.univ 17 4 5 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (11)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 17)) topNat_lt).toFinset := by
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
  [(0,2),(2,1)],
  [(0,955),(1,2),(2,982),(3,1)],
  [(0,3),(2,8),(3,168),(4,1)],
  [(0,928),(1,3),(2,793),(3,508),(4,982),(5,1)],
  [(0,4),(2,34),(3,859),(4,559),(5,793),(6,1)],
  [(0,901),(1,4),(2,91),(3,20),(4,42),(5,781),(6,982),(7,1)],
  [(0,5),(2,104),(3,633),(4,929),(5,77),(6,414),(7,263),(8,1)],
  [(0,874),(1,5),(2,219),(3,42),(4,142),(5,990),(6,930),(7,452),(8,982),(9,1)],
  [(0,6),(2,259),(3,259),(4,948),(5,686),(6,60),(7,395),(8,534),(9,707),(10,1)],
  [(0,847),(1,6),(2,70),(3,189),(4,638),(5,299),(6,398),(7,635),(8,717),(9,308),(10,982),(11,1)],
  [(0,7),(2,560),(3,64),(4,240),(5,579),(6,252),(7,368),(8,289),(9,725),(10,12),(11,138),(12,1)],
  [(0,820),(1,7),(2,15),(3,270),(4,583),(5,738),(6,259),(7,98),(8,269),(9,471),(10,685),(11,401),(12,666),(13,1)],
  [(0,8),(2,83),(3,254),(4,496),(5,396),(6,858),(7,651),(8,732),(9,119),(10,78),(11,513),(12,633),(13,405),(14,1)],
  [(0,793),(1,8),(2,786),(3,887),(4,734),(5,89),(6,41),(7,273),(8,416),(9,223),(10,921),(11,590),(13,111),(14,283),(15,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 16) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 17 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 17 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 4).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 4).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 16) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 17 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 17 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 16) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 16) (Fin 17) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 17 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 17 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 17 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 17 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 16) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 16) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 17) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 17 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 17 4 5 1009 where
  n := 3
  N := 17
  R := 16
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
  W := 11
  hw := checkWeightLeN_sound 17 4 5 (11) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -8
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 4 (-8) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [108, 983, 192, 630, 292, 609, 875, 119, 660, 646, 619, 449, 383, 985, 676, 763, 1]
private theorem kernel0List_len : kernel0List.length = 17 := by decide +kernel
def kernel0 : Fin 17 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 17 4 colsList kernel0List (repSpecsList.drop 0 |>.take 16) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 17 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 16) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 16).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)

def poly0 : List Nat := [125, 0, 756, 0, 0, 0, 203, 0, 609, 0, 875]
def poly0Rev : List Nat := [875, 0, 609, 0, 203, 0, 0, 0, 756, 0, 125]
private theorem poly0_acc : topAccumN 4 5 colsList (-8) kernel0List topNat (List.replicate 11 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 10 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys1_G

def coverPolysRev : List (List Nat) := [Sys0_L.poly0Rev, Sys1_G.poly0Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_L.system.value Sys0_L.kernel0 1 0 ≠ 0 := by
  rw [Sys0_L.value0_formula, evalHomogFrom_one_zero Sys0_L.poly0 0 10 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 17 4 5 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Sys0_L.poly0_rev] at hne
      refine ⟨Sys0_L.system, Sys0_L.kernel0, Sys0_L.kernel0_ok, ?_⟩
      rw [Sys0_L.value0_formula, show 10 = Sys0_L.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_L.poly0 t]
    · rw [← Sys1_G.poly0_rev] at hne
      refine ⟨Sys1_G.system, Sys1_G.kernel0, Sys1_G.kernel0_ok, ?_⟩
      rw [Sys1_G.value0_formula, show 10 = Sys1_G.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys1_G.poly0 t]
  · exact ⟨Sys0_L.system, Sys0_L.kernel0, Sys0_L.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 17) (centeredLabels 4) F G).card ≤ 1)
    (hD : G.M = 5 * F.M) : False :=
  no_centered_of_projective_exclusion 17 4 5 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK17L4D5

#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys0_L.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys0_L.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys0_L.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys0_L.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys0_L.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys1_G.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys1_G.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys1_G.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys1_G.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.Sys1_G.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK17L4D5.no_centered
