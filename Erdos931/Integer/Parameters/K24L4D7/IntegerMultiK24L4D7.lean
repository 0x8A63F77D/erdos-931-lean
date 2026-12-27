module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

/-! Frozen multi-system (24,4,7) codes="lg"
(l: 24x25, g: 24x26):
full Need coverage, sparse Markowitz LU pivot checks, ALL kernel vectors verified,
and genuine projective composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK24L4D7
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
  ⟨8,1,0,by decide⟩,
  ⟨10,1,0,by decide⟩,
  ⟨1,0,1,by decide⟩,
  ⟨3,0,1,by decide⟩,
  ⟨5,0,1,by decide⟩,
  ⟨7,0,1,by decide⟩,
  ⟨9,0,1,by decide⟩,
  ⟨11,0,1,by decide⟩,
  ⟨13,0,1,by decide⟩,
  ⟨15,0,1,by decide⟩,
  ⟨1,2,1,by decide⟩,
  ⟨0,1,2,by decide⟩,
  ⟨2,1,2,by decide⟩,
  ⟨4,1,2,by decide⟩,
  ⟨6,1,2,by decide⟩,
  ⟨1,0,3,by decide⟩,
  ⟨3,0,3,by decide⟩,
  ⟨5,0,3,by decide⟩,
  ⟨7,0,3,by decide⟩,
  ⟨9,0,3,by decide⟩,
  ⟨11,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 25 := by decide +kernel
def cols (i : Fin 25) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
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
  ⟨18,3,0,0,0,1,1⟩,
  ⟨19,2,0,0,0,1,1⟩,
  ⟨19,3,0,0,0,1,1⟩,
  ⟨20,2,0,0,0,1,1⟩,
  ⟨20,3,0,0,0,1,1⟩,
  ⟨21,2,0,0,0,1,1⟩,
  ⟨21,3,0,0,0,1,1⟩,
  ⟨22,2,0,0,0,1,1⟩,
  ⟨22,3,0,0,0,1,1⟩,
  ⟨23,2,0,0,0,1,1⟩,
  ⟨23,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 24 := by decide +kernel
def repSpec (r : Fin 24) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 24) (Fin 25) ℤ :=
  fun r j => specEntry 24 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 24 then i else 24 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7, 0, 0, 8, 9, 0, 0, 10, 11, 0, 0, 12, 13, 0, 0, 14, 15, 0, 0, 16, 17, 0, 0, 18, 19, 0, 0, 20, 21, 0, 0, 22, 23]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 24 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 24, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 24 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 24, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 24 × ℚ) :=
  specComb 24 4 3 0 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 24 4 0 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 24 4 3 1 1 0 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 24 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 24 4 1 1 0 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 24 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 24) : ZMod 1009 := rowScaleSpec 24 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 24) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 24) (j : Fin 25) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 24 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 6, 2, 10, 4, 7, 1, 8, 5, 9, 3, 11, 12, 14, 16, 15, 13, 22, 18, 19, 20, 21, 17, 23]
theorem pivL_len : pivL.length = 24 := by decide +kernel
def freeL : List Nat := [24]
def invPivL : List Nat := [0, 6, 2, 10, 4, 8, 1, 5, 7, 9, 3, 11, 12, 16, 13, 15, 14, 22, 18, 19, 20, 21, 17, 23, 24]
theorem pivotMap_ok : checkPivotMap 25 24 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 24 ⊕ Fin 1 ≃ Fin 25 := pivotEquivOfLists 25 24 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
theorem rpermMap_ok : checkPermMap 24 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 24) := permOfLists 24 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,949)],
  [(0,574),(1,201)],
  [(0,949),(2,245)],
  [(0,574),(1,201),(2,433),(3,628)],
  [(0,949),(2,919),(4,314)],
  [(0,574),(1,201),(2,964),(3,995),(4,535),(5,727)],
  [(0,949),(2,529),(4,286),(6,300)],
  [(0,574),(1,201),(2,559),(3,869),(4,300),(5,766),(6,975),(7,976)],
  [(0,949),(2,728),(4,940),(6,597),(8,112)],
  [(0,574),(1,201),(2,950),(3,744),(4,78),(5,966),(6,210),(7,738),(8,519),(9,296)],
  [(0,949),(2,716),(4,592),(6,862),(8,37),(10,336)],
  [(0,574),(1,201),(2,825),(3,593),(4,884),(5,858),(6,939),(7,763),(8,862),(9,896),(10,919),(11,981)],
  [(0,574),(1,201),(2,317),(3,278),(4,58),(5,175),(6,853),(7,86),(8,359),(9,22),(10,494),(11,64),(12,986)],
  [(0,574),(1,160),(2,161),(4,101),(6,4),(8,388),(10,847),(12,538),(13,12)],
  [(0,630),(1,964),(2,249),(3,92),(4,607),(5,813),(6,372),(7,945),(8,715),(9,932),(10,122),(11,142),(12,597),(13,338),(14,986)],
  [(0,630),(1,964),(2,281),(3,378),(4,212),(5,796),(6,41),(7,961),(8,327),(9,56),(10,375),(11,393),(12,253),(13,501),(14,33),(15,778)],
  [(0,574),(1,201),(2,790),(3,470),(4,99),(5,838),(6,365),(7,562),(8,96),(9,568),(10,827),(11,773),(12,634),(14,768),(15,14),(16,687)],
  [(0,27),(1,196),(2,465),(3,866),(4,1002),(5,152),(6,685),(7,577),(8,190),(9,646),(10,818),(11,252),(12,84),(13,282),(14,818),(15,994),(16,349),(17,226)],
  [(0,630),(1,964),(2,396),(3,586),(4,812),(5,183),(6,251),(7,288),(8,683),(9,356),(10,483),(11,37),(12,104),(13,647),(14,295),(15,527),(16,495),(17,510),(18,326)],
  [(0,27),(1,196),(2,738),(3,45),(4,774),(5,430),(6,904),(7,791),(8,861),(9,985),(10,388),(11,449),(12,962),(13,713),(14,713),(15,861),(16,1000),(17,508),(18,473),(19,896)],
  [(0,27),(1,196),(2,735),(3,808),(4,572),(5,622),(6,462),(7,579),(8,931),(9,996),(10,832),(11,655),(12,896),(13,986),(14,153),(15,679),(16,31),(17,360),(18,262),(19,893),(20,775)],
  [(0,27),(1,196),(2,708),(3,612),(4,583),(5,978),(6,144),(7,413),(8,442),(9,517),(10,527),(11,311),(12,34),(13,497),(14,285),(15,682),(16,576),(17,623),(18,981),(19,266),(20,657),(21,791)],
  [(0,630),(1,964),(2,970),(3,545),(4,990),(5,616),(6,293),(7,15),(8,541),(9,464),(10,154),(11,722),(12,452),(13,220),(14,288),(15,210),(16,785),(17,688),(18,913),(19,946),(20,278),(21,884),(22,122)],
  [(0,27),(1,196),(2,296),(3,125),(4,665),(5,940),(6,577),(7,723),(8,786),(9,402),(10,943),(11,696),(12,39),(13,466),(14,945),(15,901),(16,126),(17,651),(18,871),(19,967),(20,904),(21,52),(22,668),(23,213)]
]
private theorem uCols_chk_c0 : ((List.range 24).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 24) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [5, 13, 14, 18, 24]
private theorem topCheck_ok : checkTopListN 24 4 7 (17) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 24 4 7 (17) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 25 := by
  have := (checkTopListN_sound 24 4 7 (17) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 25) :
    columnWeight 24 4 7 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (17) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 24 4 7 (17) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 24 4 7 (17) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-9) (1) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 25) :=
  topIndices Finset.univ 24 4 7 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (17)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 25)) topNat_lt).toFinset := by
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
  [(0,1),(1,693),(2,1)],
  [(0,928),(1,184),(2,928),(3,1)],
  [(0,1),(1,102),(2,815),(3,351),(4,1)],
  [(0,928),(1,919),(2,579),(3,947),(4,928),(5,1)],
  [(0,1),(1,472),(2,30),(3,432),(4,893),(5,818),(6,1)],
  [(0,928),(1,213),(2,597),(3,891),(4,315),(5,183),(6,928),(7,1)],
  [(0,1),(1,556),(2,82),(3,660),(4,527),(5,55),(6,346),(7,723),(8,1)],
  [(0,928),(1,969),(2,421),(3,977),(4,700),(5,13),(6,226),(7,799),(8,928),(9,1)],
  [(0,1),(1,316),(2,183),(3,828),(4,806),(5,789),(6,52),(7,29),(8,109),(9,511),(10,1)],
  [(0,928),(1,827),(2,312),(3,572),(4,299),(5,844),(6,833),(7,313),(8,252),(9,672),(10,928),(11,1)],
  [(0,1),(1,123),(2,357),(3,850),(4,611),(5,416),(6,204),(7,259),(8,136),(9,457),(10,11),(11,560),(12,1)],
  [(0,928),(1,99),(2,344),(3,944),(4,959),(5,319),(6,629),(7,517),(8,83),(9,213),(10,118),(11,6),(12,9),(13,1)],
  [(0,1),(1,530),(2,431),(3,512),(4,178),(5,865),(6,650),(7,415),(8,711),(9,609),(10,66),(11,347),(12,952),(13,80),(14,1)],
  [(0,928),(1,735),(2,404),(3,1003),(4,717),(5,900),(6,827),(7,349),(8,931),(9,138),(10,708),(11,162),(12,496),(13,526),(14,658),(15,1)],
  [(0,1),(1,771),(2,35),(3,12),(4,514),(5,803),(6,773),(7,608),(8,843),(9,266),(10,286),(11,838),(12,243),(13,287),(14,500),(15,652),(16,1)],
  [(0,928),(1,886),(2,192),(3,143),(4,744),(5,678),(6,954),(7,191),(8,329),(9,210),(10,41),(11,765),(12,169),(13,203),(14,269),(15,52),(16,745),(17,1)],
  [(0,1),(1,477),(2,620),(3,538),(4,961),(5,103),(6,320),(7,858),(8,487),(9,451),(10,1001),(11,479),(12,347),(13,287),(14,64),(15,150),(16,506),(17,505),(18,1)],
  [(0,928),(1,258),(2,230),(3,417),(4,861),(5,879),(6,314),(7,979),(8,913),(9,510),(10,648),(11,267),(12,96),(13,307),(15,734),(16,70),(17,364),(18,893),(19,1)],
  [(0,1),(1,880),(2,413),(3,929),(4,385),(5,857),(6,643),(7,98),(8,603),(9,794),(10,985),(11,553),(12,862),(13,624),(14,495),(15,455),(16,306),(18,62),(19,73),(20,1)],
  [(0,928),(1,858),(2,853),(3,702),(4,94),(5,26),(6,385),(7,516),(8,598),(9,686),(10,935),(11,917),(12,695),(13,768),(14,652),(15,891),(16,814),(17,820),(18,829),(19,27),(20,548),(21,1)],
  [(0,1),(1,612),(2,471),(4,754),(5,116),(6,992),(7,212),(8,35),(9,156),(10,945),(11,471),(12,684),(13,577),(14,878),(15,95),(16,309),(17,270),(18,128),(19,413),(20,429),(21,315),(22,1)],
  [(0,928),(1,464),(2,191),(3,471),(4,475),(5,789),(6,368),(7,882),(8,192),(9,430),(10,139),(11,139),(12,102),(13,361),(14,128),(15,14),(16,541),(17,831),(18,912),(19,487),(20,158),(21,88),(22,818),(23,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 24) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 24 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 12).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 12).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 24) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 24 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 24) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 24) (Fin 25) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 24 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 24 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 24) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 24) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 25) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 25 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 24 4 7 1009 where
  n := 3
  N := 25
  R := 24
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
  W := 17
  hw := checkWeightLeN_sound 24 4 7 (17) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -9
  hi := 1
  exponent_bounds := checkExpBoundsN_sound 4 (-9) (1) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [86, 304, 780, 303, 619, 131, 960, 661, 628, 511, 795, 601, 809, 34, 544, 835, 487, 390, 158, 401, 515, 219, 479, 3, 1]
private theorem kernel0List_len : kernel0List.length = 25 := by decide +kernel
def kernel0 : Fin 25 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 24 4 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker0_c1 : checkKernelSpecChunk 24 4 colsList kernel0List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 24 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 4) := by
      have heq : repSpec i = (repSpecsList.drop 20 |>.take 4).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c1 _ hmem)

def poly0 : List Nat := [343, 0, 0, 0, 679, 0, 238, 0, 781, 0, 131]
def poly0Rev : List Nat := [131, 0, 781, 0, 238, 0, 679, 0, 0, 0, 343]
private theorem poly0_acc : topAccumN 4 7 colsList (-9) kernel0List topNat (List.replicate 11 0) = poly0 := by decide +kernel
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
  ⟨13,0,0,by decide⟩,
  ⟨15,0,0,by decide⟩,
  ⟨17,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨3,2,0,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨4,1,1,by decide⟩,
  ⟨6,1,1,by decide⟩,
  ⟨8,1,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨5,0,2,by decide⟩,
  ⟨7,0,2,by decide⟩,
  ⟨9,0,2,by decide⟩,
  ⟨11,0,2,by decide⟩,
  ⟨13,0,2,by decide⟩,
  ⟨0,1,3,by decide⟩,
  ⟨2,1,3,by decide⟩,
  ⟨4,1,3,by decide⟩
]
theorem colsList_len : colsList.length = 26 := by decide +kernel
def cols (i : Fin 26) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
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
  ⟨18,3,0,0,0,1,1⟩,
  ⟨19,2,0,0,0,1,1⟩,
  ⟨19,3,0,0,0,1,1⟩,
  ⟨20,2,0,0,0,1,1⟩,
  ⟨20,3,0,0,0,1,1⟩,
  ⟨21,2,0,0,0,1,1⟩,
  ⟨21,3,0,0,0,1,1⟩,
  ⟨22,2,0,0,0,1,1⟩,
  ⟨22,3,0,0,0,1,1⟩,
  ⟨23,2,0,0,0,1,1⟩,
  ⟨23,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 24 := by decide +kernel
def repSpec (r : Fin 24) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 24) (Fin 26) ℤ :=
  fun r j => specEntry 24 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 24 then i else 24 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7, 0, 0, 8, 9, 0, 0, 10, 11, 0, 0, 12, 13, 0, 0, 14, 15, 0, 0, 16, 17, 0, 0, 18, 19, 0, 0, 20, 21, 0, 0, 22, 23]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 24 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 24, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 24 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 24, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 24 × ℚ) :=
  specComb 24 4 3 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 24 4 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 24 4 3 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 24 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 24 4 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 24 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 24) : ZMod 1009 := rowScaleSpec 24 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 24) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 24) (j : Fin 26) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 24 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 9, 2, 10, 4, 14, 6, 13, 8, 11, 3, 12, 1, 15, 5, 16, 7, 17, 18, 19, 20, 21, 22, 23]
theorem pivL_len : pivL.length = 24 := by decide +kernel
def freeL : List Nat := [24, 25]
def invPivL : List Nat := [0, 12, 2, 10, 4, 14, 6, 16, 8, 1, 3, 9, 11, 7, 5, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem pivotMap_ok : checkPivotMap 26 24 2 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 24 ⊕ Fin 2 ≃ Fin 26 := pivotEquivOfLists 26 24 2 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
theorem rpermMap_ok : checkPermMap 24 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 24) := permOfLists 24 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,949)],
  [(0,949),(1,852)],
  [(0,949),(2,735)],
  [(0,949),(1,852),(2,578),(3,268)],
  [(0,949),(2,739),(4,561)],
  [(0,574),(1,726),(2,821),(3,947),(4,984),(5,48)],
  [(0,949),(2,54),(4,90),(6,897)],
  [(0,574),(1,726),(2,18),(3,972),(4,897),(5,645),(6,547),(7,132)],
  [(0,949),(2,64),(4,232),(6,9),(8,982)],
  [(0,574),(1,726),(2,168),(3,1000),(4,36),(5,845),(6,583),(7,114),(8,907),(9,170)],
  [(0,949),(2,130),(4,942),(6,989),(8,752),(10,436)],
  [(0,574),(1,726),(2,153),(3,190),(4,324),(5,225),(6,176),(7,591),(8,287),(9,266),(10,34),(11,159)],
  [(0,949),(2,578),(4,421),(6,82),(8,401),(10,682),(12,55)],
  [(0,574),(1,726),(2,985),(3,722),(4,133),(5,276),(6,555),(7,389),(8,551),(9,238),(10,258),(11,798),(12,64),(13,885)],
  [(0,949),(2,166),(4,664),(6,143),(8,686),(10,655),(12,107),(14,237)],
  [(0,630),(1,994),(2,116),(3,766),(4,155),(5,551),(6,237),(7,460),(8,419),(9,724),(10,896),(11,650),(12,194),(13,692),(14,183),(15,299)],
  [(0,949),(2,55),(4,786),(6,449),(8,263),(10,940),(12,767),(14,124),(16,108)],
  [(0,630),(1,994),(2,20),(3,480),(4,413),(5,389),(6,618),(7,916),(8,441),(9,525),(10,492),(11,94),(12,435),(13,428),(14,318),(15,854),(16,448),(17,393)],
  [(0,630),(1,994),(2,165),(3,933),(4,1001),(5,702),(6,210),(7,751),(8,738),(9,667),(10,343),(11,221),(12,930),(13,256),(14,342),(15,98),(16,143),(17,830),(18,532)],
  [(0,630),(1,994),(2,461),(3,974),(4,276),(5,371),(6,522),(7,936),(8,422),(9,811),(10,39),(11,254),(12,43),(13,752),(14,161),(15,746),(16,722),(17,387),(18,122),(19,789)],
  [(0,630),(1,994),(2,98),(3,334),(4,730),(5,421),(6,894),(7,943),(8,751),(9,345),(10,94),(11,497),(12,461),(13,848),(14,15),(15,851),(16,424),(17,341),(18,860),(19,937),(20,202)],
  [(0,630),(1,994),(2,867),(3,628),(4,698),(5,921),(6,686),(7,905),(8,894),(9,951),(10,219),(11,461),(12,173),(13,855),(14,813),(15,268),(16,265),(17,915),(18,986),(19,192),(20,190),(21,570)],
  [(0,630),(1,994),(2,725),(3,247),(4,378),(5,617),(6,515),(7,85),(8,618),(9,645),(10,557),(11,928),(12,326),(13,559),(14,828),(15,301),(16,543),(17,322),(18,353),(19,49),(20,882),(21,992),(22,598)],
  [(0,27),(1,810),(2,45),(3,341),(4,313),(5,501),(6,421),(7,74),(8,555),(9,857),(10,225),(11,172),(12,231),(13,969),(14,559),(15,21),(16,901),(17,735),(18,525),(19,81),(20,996),(21,930),(22,153),(23,22)]
]
private theorem uCols_chk_c0 : ((List.range 24).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 24) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [8, 10, 15, 22, 25]
private theorem topCheck_ok : checkTopListN 24 4 7 (17) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 24 4 7 (17) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 26 := by
  have := (checkTopListN_sound 24 4 7 (17) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 26) :
    columnWeight 24 4 7 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (17) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 24 4 7 (17) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 24 4 7 (17) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-8) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 26) :=
  topIndices Finset.univ 24 4 7 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (17)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 26)) topNat_lt).toFinset := by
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
  [(0,928),(1,3),(2,982),(3,1)],
  [(0,5),(2,13),(3,299),(4,1)],
  [(0,874),(1,5),(2,658),(3,4),(4,982),(5,1)],
  [(0,7),(2,70),(3,75),(4,443),(5,166),(6,1)],
  [(0,820),(1,7),(2,128),(3,7),(4,147),(5,803),(6,982),(7,1)],
  [(0,9),(2,246),(3,1),(4,545),(5,613),(6,55),(7,493),(8,1)],
  [(0,766),(1,9),(2,421),(3,3),(4,420),(5,748),(6,533),(7,809),(8,982),(9,1)],
  [(0,11),(2,671),(3,825),(4,966),(5,16),(6,758),(8,236),(9,437),(10,1)],
  [(0,712),(1,11),(2,45),(3,987),(4,152),(5,857),(6,723),(7,695),(8,691),(9,635),(10,982),(11,1)],
  [(0,13),(2,538),(3,941),(4,176),(5,876),(6,525),(7,254),(8,845),(9,577),(10,284),(11,879),(12,1)],
  [(0,658),(1,13),(2,609),(3,918),(4,293),(5,39),(6,960),(7,949),(8,392),(9,553),(10,404),(11,807),(12,982),(13,1)],
  [(0,15),(2,137),(3,14),(4,534),(5,238),(6,377),(7,176),(8,140),(9,106),(10,362),(11,228),(12,366),(13,871),(14,1)],
  [(0,604),(1,15),(2,337),(3,771),(4,717),(5,903),(6,920),(7,522),(8,256),(9,84),(10,316),(11,375),(12,208),(13,676),(14,982),(15,1)],
  [(0,17),(2,871),(3,587),(4,335),(5,306),(6,839),(7,537),(8,857),(9,531),(10,685),(11,234),(12,190),(13,341),(14,624),(15,244),(16,1)],
  [(0,550),(1,17),(2,699),(3,499),(4,36),(5,86),(6,554),(7,434),(8,68),(9,208),(10,676),(11,379),(12,924),(13,316),(14,305),(15,721),(16,982),(17,1)],
  [(0,19),(2,227),(3,607),(4,423),(5,167),(6,240),(7,986),(8,868),(9,118),(10,453),(11,114),(12,515),(13,771),(14,586),(15,86),(16,19),(17,518),(18,1)],
  [(0,496),(1,19),(2,934),(3,40),(4,687),(6,583),(7,418),(8,780),(9,805),(10,886),(11,977),(12,221),(13,143),(14,322),(15,275),(16,496),(17,197),(18,817),(19,1)],
  [(0,21),(2,873),(3,77),(4,608),(5,739),(6,524),(7,773),(8,780),(9,865),(10,621),(11,923),(12,687),(13,335),(14,649),(15,752),(16,189),(17,207),(18,645),(19,916),(20,1)],
  [(0,442),(1,21),(2,645),(3,324),(4,737),(5,972),(6,987),(7,780),(8,129),(9,221),(10,386),(11,274),(12,622),(13,651),(14,639),(15,986),(16,951),(17,820),(18,580),(19,641),(20,78),(21,1)],
  [(0,23),(2,584),(3,645),(4,845),(5,387),(6,92),(7,896),(8,470),(9,404),(10,1004),(11,733),(12,346),(13,9),(14,332),(15,340),(16,302),(17,791),(18,876),(19,626),(20,59),(21,840),(22,1)],
  [(0,388),(1,23),(2,376),(3,244),(4,392),(5,242),(6,543),(7,83),(8,427),(9,25),(10,135),(11,586),(12,748),(13,589),(14,117),(15,768),(16,927),(17,511),(18,332),(19,801),(20,969),(21,420),(22,988),(23,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 24) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 24 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 12).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 12).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 24) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 24 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 24) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 24) (Fin 26) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 24 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 24 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 24) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 24) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 26) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 26 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 24 4 7 1009 where
  n := 3
  N := 26
  R := 24
  free := 2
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
  W := 17
  hw := checkWeightLeN_sound 24 4 7 (17) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -8
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 4 (-8) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [161, 529, 762, 552, 716, 613, 432, 885, 957, 93, 239, 479, 295, 233, 888, 191, 850, 224, 626, 534, 929, 638, 410, 119, 1, 0]
private theorem kernel0List_len : kernel0List.length = 26 := by decide +kernel
def kernel0 : Fin 26 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 24 4 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker0_c1 : checkKernelSpecChunk 24 4 colsList kernel0List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 24 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 4) := by
      have heq : repSpec i = (repSpecsList.drop 20 |>.take 4).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c1 _ hmem)

def kernel1List : List Nat := [799, 360, 46, 108, 484, 278, 192, 939, 734, 295, 56, 613, 715, 630, 957, 782, 432, 687, 908, 421, 71, 415, 192, 866, 0, 1]
private theorem kernel1List_len : kernel1List.length = 26 := by decide +kernel
def kernel1 : Fin 26 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private theorem ker1_c0 : checkKernelSpecChunk 24 4 colsList kernel1List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker1_c1 : checkKernelSpecChunk 24 4 colsList kernel1List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 24 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
  intro i
  by_cases h_0 : i.val < 20
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 20) := by
      have heq : repSpec i = (repSpecsList.drop 0 |>.take 20).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c0 _ hmem)
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 4) := by
      have heq : repSpec i = (repSpecsList.drop 20 |>.take 4).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker1_c1 _ hmem)

def poly0 : List Nat := [0, 0, 919, 0, 0, 0, 328, 0, 957, 0, 239]
def poly0Rev : List Nat := [239, 0, 957, 0, 328, 0, 0, 0, 919, 0, 0]
private theorem poly0_acc : topAccumN 4 7 colsList (-8) kernel0List topNat (List.replicate 11 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 10 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys1_G

def coverPolysRev : List (List Nat) := [Sys1_G.poly0Rev, Sys0_L.poly0Rev]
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
    ∃ (sys : MonomialSystem 24 4 7 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Sys1_G.poly0_rev] at hne
      refine ⟨Sys1_G.system, Sys1_G.kernel0, Sys1_G.kernel0_ok, ?_⟩
      rw [Sys1_G.value0_formula, show 10 = Sys1_G.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys1_G.poly0 t]
    · rw [← Sys0_L.poly0_rev] at hne
      refine ⟨Sys0_L.system, Sys0_L.kernel0, Sys0_L.kernel0_ok, ?_⟩
      rw [Sys0_L.value0_formula, show 10 = Sys0_L.poly0.length - 1 by decide]
      rwa [← evalHornerRev_sound Sys0_L.poly0 t]
  · exact ⟨Sys0_L.system, Sys0_L.kernel0, Sys0_L.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 24) (centeredLabels 4) F G).card ≤ 1)
    (hD : G.M = 7 * F.M) : False :=
  no_centered_of_projective_exclusion 24 4 7 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK24L4D7

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys0_L.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys0_L.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys0_L.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys0_L.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys0_L.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys1_G.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys1_G.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys1_G.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys1_G.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys1_G.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.Sys1_G.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L4D7.no_centered
