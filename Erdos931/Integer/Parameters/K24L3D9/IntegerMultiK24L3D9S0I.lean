module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys0_I
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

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
  ⟨16,0,0,by decide⟩,
  ⟨18,0,0,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨1,0,1,by decide⟩,
  ⟨3,0,1,by decide⟩,
  ⟨5,0,1,by decide⟩,
  ⟨7,0,1,by decide⟩,
  ⟨9,0,1,by decide⟩,
  ⟨11,0,1,by decide⟩,
  ⟨13,0,1,by decide⟩,
  ⟨0,0,2,by decide⟩,
  ⟨2,0,2,by decide⟩,
  ⟨4,0,2,by decide⟩,
  ⟨6,0,2,by decide⟩,
  ⟨8,0,2,by decide⟩,
  ⟨1,0,3,by decide⟩,
  ⟨3,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 25 := by decide +kernel
def cols (i : Fin 25) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨12,1,0,0,0,1,1⟩,
  ⟨12,2,0,0,0,1,1⟩,
  ⟨13,1,0,0,0,1,1⟩,
  ⟨13,2,0,0,0,1,1⟩,
  ⟨14,1,0,0,0,1,1⟩,
  ⟨14,2,0,0,0,1,1⟩,
  ⟨15,1,0,0,0,1,1⟩,
  ⟨15,2,0,0,0,1,1⟩,
  ⟨16,1,0,0,0,1,1⟩,
  ⟨16,2,0,0,0,1,1⟩,
  ⟨17,1,0,0,0,1,1⟩,
  ⟨17,2,0,0,0,1,1⟩,
  ⟨18,1,0,0,0,1,1⟩,
  ⟨18,2,0,0,0,1,1⟩,
  ⟨19,1,0,0,0,1,1⟩,
  ⟨19,2,0,0,0,1,1⟩,
  ⟨20,1,0,0,0,1,1⟩,
  ⟨20,2,0,0,0,1,1⟩,
  ⟨21,1,0,0,0,1,1⟩,
  ⟨21,2,0,0,0,1,1⟩,
  ⟨22,1,0,0,0,1,1⟩,
  ⟨22,2,0,0,0,1,1⟩,
  ⟨23,1,0,0,0,1,1⟩,
  ⟨23,2,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 24 := by decide +kernel
def repSpec (r : Fin 24) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 24) (Fin 25) ℤ :=
  fun r j => specEntry 24 3 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 24 then i else 24 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 3 then j else 3 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 4, 5, 0, 6, 7, 0, 8, 9, 0, 10, 11, 0, 12, 13, 0, 14, 15, 0, 16, 17, 0, 18, 19, 0, 20, 21, 0, 22, 23]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 3 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 24 :=
  ⟨(collapsedBaseTable.getD (((ri * 3 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 24, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 24 :=
  let base := groupBaseTable.getD (((a.i * 3 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 24, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 24 × ℚ) :=
  specComb 24 3 3 0 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 24 3 0 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 24 3 3 1 1 0 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 24 3 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 24 3 1 1 0 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 24 ∧ rs.j < 3 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 24) : ZMod 1009 := rowScaleSpec 24 3 3 (repSpec r)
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
        (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
        (tagModNat 24 (repSpec r).i) (tagModNat 3 (repSpec r).j)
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

def pivL : List Nat := [10, 0, 2, 11, 4, 12, 6, 13, 8, 14, 1, 15, 5, 16, 9, 17, 7, 18, 3, 19, 20, 21, 22, 23]
theorem pivL_len : pivL.length = 24 := by decide +kernel
def freeL : List Nat := [24]
def invPivL : List Nat := [1, 10, 2, 18, 4, 12, 6, 16, 8, 14, 0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 20, 21, 22, 23, 24]
theorem pivotMap_ok : checkPivotMap 25 24 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 24 ⊕ Fin 1 ≃ Fin 25 := pivotEquivOfLists 25 24 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def invRpermL : List Nat := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
theorem rpermMap_ok : checkPermMap 24 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 24) := permOfLists 24 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,30)],
  [(0,512),(1,945)],
  [(0,512),(1,945),(2,934)],
  [(0,648),(1,162),(2,823),(3,795)],
  [(0,512),(1,945),(2,913),(4,604)],
  [(0,648),(1,162),(2,631),(3,509),(4,835),(5,939)],
  [(0,512),(1,945),(2,221),(4,221),(6,252)],
  [(0,648),(1,162),(2,921),(3,962),(4,593),(5,53),(6,997),(7,865)],
  [(0,512),(1,945),(2,673),(4,480),(6,232),(8,804)],
  [(0,648),(1,162),(2,504),(3,1003),(4,236),(5,814),(6,172),(7,46),(8,457),(9,439)],
  [(0,512),(1,945),(2,497),(4,36),(6,320),(8,55),(10,537)],
  [(0,648),(1,162),(2,787),(3,363),(4,170),(5,22),(6,803),(7,555),(8,96),(9,143),(10,970),(11,541)],
  [(0,512),(1,945),(2,642),(4,330),(6,435),(8,313),(10,461),(12,826)],
  [(0,648),(1,162),(2,307),(3,657),(4,558),(5,642),(6,748),(7,904),(8,943),(9,217),(10,244),(11,910),(12,444),(13,283)],
  [(0,512),(1,945),(2,500),(4,575),(6,971),(8,473),(10,791),(12,965),(14,874)],
  [(0,648),(1,162),(2,23),(3,276),(4,348),(5,140),(6,146),(7,743),(8,785),(9,339),(10,141),(11,683),(12,290),(13,453),(14,551),(15,558)],
  [(0,512),(1,945),(2,468),(4,652),(6,251),(8,801),(10,30),(12,698),(14,57),(16,313)],
  [(0,694),(1,662),(2,346),(3,58),(4,120),(5,589),(6,225),(7,875),(8,146),(9,257),(10,68),(11,897),(12,770),(13,95),(14,183),(15,164),(16,873),(17,753)],
  [(0,512),(1,945),(2,831),(4,766),(6,45),(8,702),(10,293),(12,144),(14,618),(16,583),(18,391)],
  [(0,694),(1,662),(2,338),(3,10),(4,461),(5,795),(6,307),(7,216),(8,990),(9,849),(10,188),(11,246),(12,235),(13,181),(14,462),(15,603),(16,955),(17,122),(18,410),(19,21)],
  [(0,694),(1,662),(2,266),(3,587),(4,719),(5,918),(6,993),(7,891),(8,118),(9,48),(10,639),(11,84),(12,1004),(13,74),(14,42),(15,362),(16,436),(17,741),(18,461),(19,969),(20,520)],
  [(0,694),(1,662),(2,627),(3,735),(4,369),(5,119),(6,174),(7,734),(8,999),(9,661),(10,81),(11,978),(12,641),(13,718),(14,406),(15,803),(16,287),(17,532),(18,612),(19,987),(20,664),(21,971)],
  [(0,694),(1,662),(2,849),(3,49),(4,40),(5,773),(6,134),(7,105),(8,380),(9,271),(10,812),(11,768),(12,923),(13,796),(14,555),(15,719),(16,450),(17,63),(18,159),(19,603),(20,639),(21,61),(22,26)],
  [(0,27),(1,27),(2,351),(3,132),(4,332),(5,473),(6,456),(7,862),(8,28),(9,336),(10,980),(11,837),(12,842),(13,934),(14,184),(15,938),(16,31),(17,612),(18,690),(19,996),(20,448),(21,836),(22,958),(23,20)]
]
private theorem uCols_chk_c0 : ((List.range 24).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 24) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [9, 10, 17, 22, 24]
private theorem topCheck_ok : checkTopListN 24 3 9 (18) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 24 3 9 (18) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 25 := by
  have := (checkTopListN_sound 24 3 9 (18) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 25) :
    columnWeight 24 3 9 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (18) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 24 3 9 (18) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 24 3 9 (18) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-6) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 25) :=
  topIndices Finset.univ 24 3 9 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (18)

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
  [(1,1)],
  [(1,1),(2,1)],
  [(0,1),(2,1001),(3,1)],
  [(1,1),(2,815),(3,386),(4,1)],
  [(0,1),(2,543),(3,341),(4,1001),(5,1)],
  [(1,1),(2,30),(3,934),(4,893),(5,112),(6,1)],
  [(0,1),(2,769),(3,739),(4,928),(5,332),(6,1001),(7,1)],
  [(1,1),(2,82),(3,522),(4,527),(5,215),(6,267),(7,82),(8,1)],
  [(0,1),(2,353),(3,152),(4,829),(5,378),(6,891),(7,595),(8,1001),(9,1)],
  [(1,1),(2,183),(3,321),(4,806),(5,545),(6,941),(7,706),(8,560),(9,60),(10,1)],
  [(0,1),(2,554),(3,458),(4,615),(5,968),(6,544),(7,738),(8,565),(9,800),(10,1001),(11,1)],
  [(1,1),(2,357),(3,70),(4,611),(5,607),(6,826),(7,743),(8,585),(9,738),(10,492),(11,237),(12,1)],
  [(0,1),(2,171),(3,637),(4,157),(5,12),(6,455),(7,771),(8,365),(9,510),(10,100),(11,431),(12,1001),(13,1)],
  [(1,1),(2,431),(3,519),(4,178),(5,578),(6,445),(7,477),(8,84),(9,943),(10,324),(11,550),(12,809),(13,669),(14,1)],
  [(0,1),(2,588),(3,489),(4,594),(5,472),(6,476),(7,335),(8,337),(9,829),(10,435),(11,506),(12,591),(13,458),(14,1001),(15,1)],
  [(1,1),(2,35),(3,3),(4,514),(5,793),(6,939),(7,784),(8,335),(9,424),(10,748),(11,215),(12,750),(13,516),(14,5),(15,877),(16,1)],
  [(0,1),(2,729),(3,47),(4,933),(5,659),(6,560),(7,39),(8,347),(9,13),(10,70),(11,599),(12,54),(13,796),(14,969),(15,486),(16,1001),(17,1)],
  [(1,1),(2,620),(3,288),(4,961),(5,1000),(6,885),(7,102),(8,836),(9,700),(10,318),(11,73),(12,53),(13,59),(14,562),(15,435),(16,676),(17,701),(18,1)],
  [(0,1),(2,85),(3,763),(4,384),(5,925),(6,992),(7,284),(8,375),(9,609),(10,483),(11,610),(12,585),(13,289),(14,549),(15,284),(16,646),(17,44),(18,1001),(19,1)],
  [(1,1),(2,413),(3,952),(4,385),(5,659),(6,511),(7,214),(8,46),(9,579),(10,989),(11,419),(12,664),(13,120),(14,688),(15,211),(16,566),(17,977),(18,19),(19,667),(20,1)],
  [(0,1),(2,732),(3,185),(4,956),(5,1003),(6,957),(7,358),(8,641),(9,344),(10,160),(11,647),(12,742),(13,135),(14,550),(15,523),(16,517),(17,718),(18,857),(19,719),(20,359),(21,1)],
  [(1,1),(2,471),(3,414),(4,754),(5,15),(6,28),(7,938),(8,491),(9,102),(10,744),(11,532),(12,385),(13,824),(14,678),(15,919),(16,54),(17,217),(18,190),(19,928),(20,238),(21,332),(22,1)],
  [(0,1),(2,268),(3,109),(4,22),(5,814),(6,785),(7,753),(8,108),(9,899),(10,102),(11,854),(12,956),(13,654),(14,630),(15,318),(16,577),(17,224),(18,498),(19,921),(20,549),(21,567),(22,537),(23,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 24) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
        (tagModNat 24 rs.i) (tagModNat 3 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 12).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 12).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 24) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 24 rs.i)) (intMod1009 (labelZ 3 rs.j))
        (tagModNat 24 rs.i) (tagModNat 3 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 24) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0_1 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 24) (Fin 25) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 24 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
      (tagModNat 24 (repSpec r).i) (tagModNat 3 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 24 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 3 (repSpec (rperm i)).j))
      (tagModNat 24 (repSpec (rperm i)).i)
      (tagModNat 3 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0_1 : i.val < 12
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

def system : MonomialSystem 24 3 9 1009 where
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
  W := 18
  hw := checkWeightLeN_sound 24 3 9 (18) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -6
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 3 (-6) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [811, 328, 360, 302, 356, 562, 305, 943, 809, 279, 479, 699, 844, 727, 313, 374, 381, 986, 555, 150, 328, 232, 858, 840, 1]
private theorem kernel0List_len : kernel0List.length = 25 := by decide +kernel
def kernel0 : Fin 25 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 24 3 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker0_c1 : checkKernelSpecChunk 24 3 colsList kernel0List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  by_cases h_0_1 : i.val < 20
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

def poly0 : List Nat := [729, 0, 886, 0, 802, 0, 279, 0, 479]
def poly0Rev : List Nat := [479, 0, 279, 0, 802, 0, 886, 0, 729]
private theorem poly0_acc : topAccumN 3 9 colsList (-6) kernel0List topNat (List.replicate 9 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 8 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys0_I

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys0_I.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys0_I.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys0_I.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys0_I.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys0_I.value0_formula
