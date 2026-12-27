module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys0_D
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsList : List (Col 4) :=
  [
  ⟨1,0,0,by decide⟩,
  ⟨3,0,0,by decide⟩,
  ⟨5,0,0,by decide⟩,
  ⟨7,0,0,by decide⟩,
  ⟨9,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨3,2,0,by decide⟩,
  ⟨5,2,0,by decide⟩,
  ⟨1,4,0,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨3,1,1,by decide⟩,
  ⟨5,1,1,by decide⟩,
  ⟨7,1,1,by decide⟩,
  ⟨1,3,1,by decide⟩,
  ⟨3,3,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨5,0,2,by decide⟩,
  ⟨7,0,2,by decide⟩,
  ⟨9,0,2,by decide⟩,
  ⟨1,2,2,by decide⟩,
  ⟨3,2,2,by decide⟩,
  ⟨5,2,2,by decide⟩,
  ⟨1,4,2,by decide⟩,
  ⟨1,1,3,by decide⟩,
  ⟨3,1,3,by decide⟩,
  ⟨5,1,3,by decide⟩,
  ⟨7,1,3,by decide⟩,
  ⟨1,3,3,by decide⟩,
  ⟨3,3,3,by decide⟩,
  ⟨1,0,4,by decide⟩,
  ⟨3,0,4,by decide⟩,
  ⟨5,0,4,by decide⟩,
  ⟨7,0,4,by decide⟩,
  ⟨9,0,4,by decide⟩,
  ⟨1,2,4,by decide⟩,
  ⟨3,2,4,by decide⟩,
  ⟨5,2,4,by decide⟩,
  ⟨1,4,4,by decide⟩
]
theorem colsList_len : colsList.length = 39 := by decide +kernel
def cols (i : Fin 39) : Col 4 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨3,2,1,0,0,1,1⟩,
  ⟨3,3,1,0,0,1,1⟩,
  ⟨4,2,0,0,0,1,1⟩,
  ⟨4,2,0,0,1,1,1⟩,
  ⟨4,2,0,0,0,1,2⟩,
  ⟨4,2,0,0,0,2,1⟩,
  ⟨4,2,0,1,0,1,1⟩,
  ⟨4,3,0,0,0,1,1⟩,
  ⟨4,3,0,0,1,1,1⟩,
  ⟨4,3,0,0,0,1,2⟩,
  ⟨4,3,0,0,0,2,1⟩,
  ⟨4,3,0,1,0,1,1⟩,
  ⟨4,2,1,0,0,1,1⟩,
  ⟨4,3,1,0,0,1,1⟩,
  ⟨5,2,0,0,0,1,1⟩,
  ⟨5,2,0,0,1,1,1⟩,
  ⟨5,2,0,0,0,1,2⟩,
  ⟨5,2,0,0,0,2,1⟩,
  ⟨5,2,0,1,0,1,1⟩,
  ⟨5,3,0,0,0,1,1⟩,
  ⟨5,3,0,0,1,1,1⟩,
  ⟨5,3,0,0,0,1,2⟩,
  ⟨5,3,0,0,0,2,1⟩,
  ⟨5,3,0,1,0,1,1⟩,
  ⟨5,2,1,0,0,1,1⟩,
  ⟨5,3,1,0,0,1,1⟩,
  ⟨6,2,0,0,0,1,1⟩,
  ⟨6,2,0,0,1,1,1⟩,
  ⟨6,2,0,0,0,1,2⟩,
  ⟨6,2,0,0,0,2,1⟩,
  ⟨6,2,0,1,0,1,1⟩,
  ⟨6,3,0,0,0,1,1⟩,
  ⟨6,3,0,0,1,1,1⟩,
  ⟨6,3,0,0,0,1,2⟩,
  ⟨6,3,0,0,0,2,1⟩,
  ⟨6,3,0,1,0,1,1⟩,
  ⟨6,2,1,0,0,1,1⟩,
  ⟨6,3,1,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 38 := by decide +kernel
def repSpec (r : Fin 38) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 38) (Fin 39) ℤ :=
  fun r j => specEntry 7 4 4 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 7 then i else 7 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 12, 0, 7, 11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 18, 24, 0, 19, 23, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 30, 36, 0, 31, 35, 37, 0]
def jetTable : List Nat := [0, 1, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 2 && y == 1 then 2 else 3

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 2 + a.r) * 2 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 38 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 2 + r) * 2 + dd) 0 - 1 + h) % 38, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 38 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 2 + a.r) * 2 + a.d) 0
  let off := jetTable.getD (((a.r * 2 + a.d) * 3 + pairIdx a.x a.y) * 4 + a.t) 0
  ⟨(base + off) % 38, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 38 × ℚ) :=
  specComb 7 4 4 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 7 4 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 7 4 4 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 7 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 7 4 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 7 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 38) : ZMod 1009 := rowScaleSpec 7 4 4 (repSpec r)
theorem rowScaleVec_ne (r : Fin 38) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 38) (j : Fin 39) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 4
        (intMod1009 (labelZ 7 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 7 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 5, 8, 6, 7, 13, 21, 9, 2, 4, 1, 3, 12, 32, 18, 16, 24, 17, 19, 14, 25, 11, 23, 22, 15, 20, 26, 27, 28, 29, 30, 31, 35, 33, 34, 10, 36, 37]
theorem pivL_len : pivL.length = 38 := by decide +kernel
def freeL : List Nat := [38]
def invPivL : List Nat := [0, 10, 8, 11, 9, 1, 3, 4, 2, 7, 35, 21, 12, 5, 19, 24, 15, 17, 14, 18, 25, 6, 23, 22, 16, 20, 26, 27, 28, 29, 30, 31, 13, 33, 34, 32, 36, 37, 38]
theorem pivotMap_ok : checkPivotMap 39 38 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 38 ⊕ Fin 1 ≃ Fin 39 := pivotEquivOfLists 39 38 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 6, 18, 30, 11, 23, 35, 16, 31, 37, 5, 12, 13, 14, 15, 8, 17, 24, 19, 20, 21, 22, 2, 3, 25, 26, 27, 28, 29, 4, 9, 32, 33, 34, 36, 7, 10]
def invRpermL : List Nat := [0, 1, 23, 24, 30, 11, 2, 36, 16, 31, 37, 5, 12, 13, 14, 15, 8, 17, 3, 19, 20, 21, 22, 6, 18, 25, 26, 27, 28, 29, 4, 9, 32, 33, 34, 7, 35, 10]
theorem rpermMap_ok : checkPermMap 38 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 38) := permOfLists 38 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,960)],
  [(0,960),(1,536)],
  [(0,960),(1,315),(2,559)],
  [(2,225),(3,341)],
  [(2,900),(3,766),(4,37)],
  [(0,7),(1,384),(2,988),(3,392),(4,116),(5,456)],
  [(2,420),(3,989),(4,577),(5,664),(6,115)],
  [(0,7),(1,884),(2,661),(3,467),(4,375),(5,915),(6,220),(7,46)],
  [(8,274)],
  [(8,523),(9,698)],
  [(8,900),(9,72),(10,37)],
  [(8,348),(9,906),(10,179),(11,930)],
  [(2,487),(3,590),(4,753),(5,585),(6,935),(7,410),(8,392),(9,554),(10,158),(11,385),(12,300)],
  [(8,280),(11,419),(12,474),(13,937)],
  [(8,96),(9,911),(10,954),(11,324),(12,835),(13,518),(14,780)],
  [(8,631),(9,333),(10,45),(11,587),(12,862),(13,81),(14,325),(15,461)],
  [(0,865),(1,852),(2,939),(3,172),(4,641),(5,534),(6,389),(7,707),(8,60),(9,362),(10,201),(11,721),(12,500),(13,824),(14,383),(15,202),(16,509)],
  [(8,6),(11,330),(12,441),(13,479),(14,185),(15,892),(16,309),(17,498)],
  [(8,527),(9,958),(11,235),(12,633),(13,516),(14,614),(15,667),(16,909),(17,936),(18,685)],
  [(2,785),(3,892),(4,221),(5,142),(6,100),(7,764),(8,576),(9,341),(10,91),(11,819),(12,79),(13,708),(14,354),(15,882),(16,219),(17,953),(18,467),(19,428)],
  [(2,40),(3,974),(4,512),(5,953),(6,455),(7,649),(8,361),(9,413),(10,770),(11,871),(12,651),(13,708),(14,2),(15,549),(16,378),(17,283),(18,988),(19,773),(20,813)],
  [(2,374),(3,611),(4,541),(5,908),(6,50),(7,77),(8,159),(9,472),(10,59),(11,1007),(12,333),(13,494),(14,766),(15,132),(16,77),(17,526),(18,251),(19,370),(20,908),(21,87)],
  [(0,1008),(1,361),(2,214),(3,187),(4,121),(5,209),(6,544),(7,499),(8,311),(9,141),(10,547),(11,298),(12,619),(13,684),(14,987),(15,226),(16,985),(17,110),(18,93),(19,811),(20,562),(21,799),(22,770)],
  [(2,671),(3,679),(4,1),(5,264),(6,753),(7,470),(8,187),(9,649),(10,983),(11,398),(12,121),(13,86),(14,921),(15,558),(16,928),(17,834),(18,441),(19,723),(20,158),(21,90),(23,857)],
  [(0,1008),(1,72),(2,448),(5,793),(6,833),(7,165),(8,947),(9,799),(10,594),(11,777),(12,477),(13,364),(14,581),(15,973),(16,580),(17,473),(18,202),(19,383),(20,988),(21,906),(23,474),(24,836)],
  [(0,1008),(2,105),(3,598),(4,565),(5,164),(6,155),(7,59),(8,216),(9,449),(10,89),(11,556),(12,710),(13,111),(14,907),(15,1),(16,619),(17,130),(18,44),(19,834),(20,422),(21,786),(23,121),(24,337),(25,176)],
  [(2,160),(3,400),(4,497),(5,329),(6,339),(7,104),(8,782),(9,16),(10,68),(11,107),(12,813),(13,584),(14,632),(15,81),(16,849),(17,293),(18,389),(19,346),(20,305),(21,205),(23,394),(24,891),(25,892),(26,367)],
  [(2,640),(3,150),(4,451),(5,635),(6,203),(7,463),(8,655),(9,437),(10,567),(11,842),(12,534),(13,476),(14,209),(15,810),(16,785),(17,589),(18,333),(19,739),(20,438),(21,656),(23,636),(24,228),(25,620),(26,775),(27,1005)],
  [(0,865),(1,121),(2,895),(3,516),(4,914),(5,115),(6,651),(7,359),(8,844),(9,417),(10,815),(11,298),(12,515),(13,500),(14,723),(15,900),(17,265),(18,499),(19,164),(20,376),(21,137),(22,853),(23,67),(24,384),(25,234),(26,900),(27,80),(28,764)],
  [(2,120),(3,904),(4,527),(5,988),(6,193),(7,715),(8,537),(9,474),(10,630),(11,338),(12,570),(13,175),(14,380),(15,75),(16,6),(17,32),(18,405),(19,424),(20,818),(21,235),(22,531),(23,203),(24,356),(25,82),(26,237),(27,490),(28,877),(29,447)],
  [(0,453),(1,84),(2,859),(5,757),(6,131),(7,697),(9,155),(10,90),(11,427),(12,237),(13,177),(14,16),(15,234),(16,493),(17,725),(18,533),(19,307),(20,204),(21,555),(23,730),(24,800),(25,790),(26,103),(27,811),(28,551),(29,67),(30,702)],
  [(8,522),(9,405),(10,82),(11,357),(12,44),(13,592),(14,622),(15,693),(16,171),(17,965),(18,190),(19,766),(20,634),(21,305),(23,773),(24,48),(25,567),(26,1000),(27,662),(28,848),(29,344),(30,227),(31,55)],
  [(0,453),(1,681),(2,61),(3,290),(4,252),(5,935),(6,596),(7,468),(8,706),(9,320),(10,779),(11,768),(12,777),(13,560),(14,978),(15,379),(16,441),(17,383),(18,975),(19,746),(20,472),(21,374),(22,100),(23,736),(24,266),(25,108),(26,167),(27,34),(28,208),(29,517),(30,853),(31,569),(32,691)],
  [(8,444),(9,808),(10,124),(11,601),(12,61),(13,42),(14,298),(15,297),(16,640),(17,535),(18,781),(19,961),(20,337),(21,708),(23,141),(24,703),(25,578),(26,558),(27,1008),(28,912),(29,848),(30,906),(31,694),(32,918),(33,602)],
  [(8,41),(9,647),(11,650),(12,976),(13,479),(14,908),(15,898),(16,614),(17,567),(18,52),(19,207),(20,880),(21,226),(23,481),(24,908),(25,261),(26,759),(27,133),(28,971),(29,844),(30,345),(31,791),(32,520),(33,247),(34,917)],
  [(2,598),(3,970),(4,410),(5,736),(6,666),(7,408),(8,366),(9,873),(10,834),(11,464),(12,48),(13,798),(14,359),(15,331),(16,147),(17,649),(18,679),(19,387),(20,279),(21,231),(23,279),(24,257),(25,401),(26,172),(27,830),(28,18),(29,218),(30,364),(31,622),(32,24),(33,182),(34,310),(35,463)],
  [(2,784),(3,263),(4,993),(5,579),(6,134),(7,743),(8,540),(9,939),(10,829),(11,606),(12,211),(13,386),(14,76),(15,50),(16,117),(17,384),(18,738),(19,467),(20,685),(21,871),(22,591),(23,173),(24,155),(25,686),(26,791),(27,975),(28,354),(29,993),(30,225),(31,255),(32,741),(33,485),(34,761),(35,891),(36,307)],
  [(2,109),(3,826),(4,284),(5,631),(6,225),(7,463),(8,725),(9,960),(10,295),(11,325),(12,866),(13,985),(14,729),(15,15),(16,175),(17,25),(18,960),(19,41),(20,690),(21,326),(22,375),(23,379),(24,623),(25,701),(26,380),(27,989),(28,523),(29,506),(30,647),(31,409),(32,829),(33,392),(34,710),(35,682),(36,846),(37,686)]
]
private theorem uCols_chk_c0 : ((List.range 25).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
private theorem uCols_chk_c1 : ((List.range 13).all fun off => checkUCol (25 + off) (uCols.getD (25 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 38) : checkUCol j.val (uCols.getD j.val []) = true := by
  by_cases h_0 : j.val < 25
  ·
    have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (j.val - 0) = j.val by omega] using h
  ·
    have h := List.all_eq_true.mp uCols_chk_c1 (j.val - 25) (List.mem_range.mpr (by omega))
    simpa only [show 25 + (j.val - 25) = j.val by omega] using h

def topNat : List Nat := [4, 7, 8, 12, 14, 19, 22, 23, 27, 29, 34, 37, 38]
private theorem topCheck_ok : checkTopListN 7 4 2 (9) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 7 4 2 (9) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 39 := by
  have := (checkTopListN_sound 7 4 2 (9) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 39) :
    columnWeight 7 4 2 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (9) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 7 4 2 (9) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 7 4 2 (9) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-12) (4) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 39) :=
  topIndices Finset.univ 7 4 2 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (9)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 39)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def lRows : List (List (Nat × Nat)) := [
  [(0,1)],
  [(0,81),(1,1)],
  [(1,218),(2,1)],
  [(1,436),(2,2),(3,1)],
  [(1,654),(2,3),(3,4),(4,1)],
  [(1,506),(2,766),(3,81),(4,791),(5,1)],
  [(1,3),(2,523),(3,405),(4,573),(5,487),(6,1)],
  [(1,509),(2,280),(3,206),(4,598),(5,120),(6,58),(7,1)],
  [(0,4),(3,337),(4,639),(5,622),(6,198),(7,895),(8,1)],
  [(0,486),(1,6),(3,379),(4,883),(5,510),(6,921),(7,744),(8,16),(9,1)],
  [(0,81),(1,1),(3,694),(4,347),(5,48),(6,261),(7,421),(8,686),(9,620),(10,1)],
  [(0,32),(3,674),(4,67),(5,574),(6,554),(7,829),(8,505),(9,667),(10,702),(11,1)],
  [(0,1),(3,883),(4,21),(5,856),(6,715),(7,651),(8,678),(9,744),(10,970),(11,699),(12,1)],
  [(0,81),(1,1),(3,974),(4,174),(5,23),(6,877),(7,960),(8,432),(9,733),(10,877),(11,115),(12,833),(13,1)],
  [(0,4),(3,337),(4,639),(5,669),(6,767),(7,973),(8,1),(12,734),(13,989),(14,1)],
  [(5,265),(6,808),(7,357),(12,381),(13,745),(14,707),(15,1)],
  [(5,776),(6,106),(7,983),(12,501),(13,468),(14,183),(15,161),(16,1)],
  [(0,64),(3,347),(4,134),(5,990),(6,986),(7,778),(8,16),(12,496),(13,994),(14,111),(15,491),(16,246),(17,1)],
  [(0,1),(3,505),(4,967),(5,992),(6,395),(7,589),(8,758),(9,326),(10,417),(11,888),(12,917),(13,725),(14,189),(15,290),(16,83),(17,810),(18,1)],
  [(0,324),(1,4),(3,486),(4,682),(5,92),(7,415),(8,81),(12,726),(13,799),(14,478),(15,750),(16,424),(17,948),(19,1)],
  [(5,543),(6,664),(7,901),(12,16),(13,276),(14,14),(16,806),(17,397),(19,116),(20,1)],
  [(0,324),(1,4),(3,486),(4,682),(5,49),(6,518),(7,844),(8,81),(12,410),(13,712),(14,893),(15,234),(16,61),(17,995),(19,290),(20,373),(21,1)],
  [(0,139),(1,64),(3,713),(4,822),(5,807),(6,462),(7,789),(8,287),(12,673),(13,46),(14,119),(15,1005),(16,464),(17,701),(19,362),(20,413),(21,829),(22,1)],
  [(0,2),(3,925),(4,824),(5,873),(6,990),(7,104),(8,473),(9,357),(10,170),(11,946),(12,597),(13,42),(14,939),(15,306),(16,715),(17,371),(19,217),(20,740),(21,525),(22,572),(23,1)],
  [(5,637),(6,750),(7,783),(12,521),(13,936),(14,722),(15,571),(16,221),(17,652),(19,450),(20,70),(21,802),(22,400),(23,993),(24,1)],
  [(0,81),(1,1),(3,869),(4,661),(5,154),(6,413),(7,880),(8,858),(9,172),(10,480),(11,289),(12,276),(13,345),(14,56),(15,595),(16,145),(17,787),(18,105),(19,762),(20,532),(21,225),(22,290),(23,655),(24,401),(25,1)],
  [(0,6),(3,759),(4,959),(6,158),(7,767),(8,922),(9,436),(12,499),(13,334),(14,134),(15,299),(16,948),(17,545),(18,369),(19,669),(20,164),(21,991),(22,823),(23,617),(24,188),(25,444),(26,1)],
  [(5,902),(6,677),(7,133),(12,149),(13,622),(14,610),(15,405),(16,1000),(17,258),(18,536),(19,515),(20,722),(21,66),(22,946),(23,997),(24,783),(25,341),(26,766),(27,1)],
  [(0,6),(3,759),(4,959),(5,423),(6,884),(7,817),(8,922),(9,436),(12,382),(13,228),(14,53),(15,40),(17,370),(18,227),(19,711),(20,337),(21,554),(22,825),(23,850),(24,469),(25,241),(26,671),(27,355),(28,1)],
  [(0,96),(3,36),(4,209),(5,652),(6,602),(7,676),(8,626),(9,922),(12,317),(13,283),(14,234),(15,538),(16,95),(17,754),(18,418),(19,140),(20,557),(21,957),(22,83),(23,241),(24,142),(25,371),(26,919),(27,306),(28,684),(29,1)],
  [(0,2),(3,925),(4,824),(5,277),(6,41),(7,412),(8,473),(9,357),(10,170),(11,946),(12,941),(13,971),(14,999),(15,159),(16,170),(17,762),(19,554),(20,12),(21,477),(22,146),(24,676),(25,435),(26,660),(27,959),(28,702),(29,689),(30,1)],
  [(0,162),(1,2),(3,313),(4,341),(5,483),(6,235),(7,708),(8,980),(9,665),(10,653),(11,951),(12,847),(13,405),(14,438),(15,288),(16,570),(17,748),(19,92),(20,189),(21,234),(22,220),(23,541),(24,202),(25,842),(26,860),(27,1005),(28,639),(29,157),(30,429),(31,1)],
  [(5,310),(6,39),(7,28),(12,476),(14,314),(15,744),(16,169),(17,668),(18,788),(19,867),(20,988),(21,84),(22,26),(23,821),(24,1000),(25,898),(26,433),(27,805),(28,392),(29,819),(30,536),(31,432),(32,1)],
  [(0,486),(1,6),(3,379),(4,883),(5,897),(6,477),(7,575),(8,16),(9,1),(12,133),(13,699),(14,417),(15,291),(16,703),(17,882),(18,740),(19,783),(20,5),(21,441),(22,746),(23,6),(24,540),(25,20),(26,684),(27,543),(28,1000),(29,557),(30,843),(31,326),(32,483),(33,1)],
  [(0,713),(1,96),(3,10),(4,2),(5,19),(6,769),(7,354),(8,256),(9,16),(12,321),(13,440),(14,298),(15,570),(16,631),(17,16),(18,67),(19,632),(20,619),(21,558),(22,10),(23,461),(24,428),(25,815),(26,238),(27,505),(28,694),(29,12),(30,921),(31,72),(32,109),(33,589),(34,1)],
  [(0,1),(3,884),(4,442),(5,674),(6,995),(7,730),(8,432),(9,917),(10,436),(12,162),(13,359),(14,393),(15,913),(16,699),(17,533),(18,834),(19,594),(20,823),(21,480),(22,861),(23,901),(24,89),(25,348),(26,465),(27,174),(28,296),(29,198),(30,927),(31,9),(33,768),(34,530),(35,1)],
  [(0,162),(1,2),(3,313),(4,341),(5,878),(6,55),(7,720),(8,980),(9,665),(10,653),(11,951),(12,995),(13,697),(14,78),(15,173),(16,331),(17,270),(19,568),(21,861),(22,69),(23,686),(24,255),(25,265),(26,750),(27,677),(28,190),(29,383),(30,783),(31,44),(32,542),(33,630),(34,71),(36,1)],
  [(0,574),(1,32),(3,972),(4,411),(5,55),(6,864),(7,287),(8,545),(9,550),(10,358),(11,81),(12,65),(13,12),(15,358),(16,563),(17,663),(19,492),(20,123),(21,694),(22,157),(23,481),(24,137),(25,10),(26,885),(27,254),(28,240),(29,312),(30,600),(31,562),(32,296),(33,505),(34,1002),(36,764),(37,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 12).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 12).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 38) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 7 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c1 :
    ((List.range 12).all fun off => checkLRow (12 + off) (lRows.getD (12 + off) [])) = true := by decide +kernel
private theorem lu_chk_c1 :
    ((List.range 12).all fun off =>
      let i := 12 + off
      let rs := repSpecsList.getD (rpermL.getD i 38) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 7 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c2 :
    ((List.range 12).all fun off => checkLRow (24 + off) (lRows.getD (24 + off) [])) = true := by decide +kernel
private theorem lu_chk_c2 :
    ((List.range 12).all fun off =>
      let i := 24 + off
      let rs := repSpecsList.getD (rpermL.getD i 38) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 7 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_chk_c3 :
    ((List.range 2).all fun off => checkLRow (36 + off) (lRows.getD (36 + off) [])) = true := by decide +kernel
private theorem lu_chk_c3 :
    ((List.range 2).all fun off =>
      let i := 36 + off
      let rs := repSpecsList.getD (rpermL.getD i 38) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 7 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 7 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 38) : checkLRow i.val (lRows.getD i.val []) = true := by
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    by_cases h_1 : i.val < 24
    ·
      have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
      simpa only [show 12 + (i.val - 12) = i.val by omega] using h
    ·
      by_cases h_2 : i.val < 36
      ·
        have h := List.all_eq_true.mp lRows_chk_c2 (i.val - 24) (List.mem_range.mpr (by omega))
        simpa only [show 24 + (i.val - 24) = i.val by omega] using h
      ·
        have h := List.all_eq_true.mp lRows_chk_c3 (i.val - 36) (List.mem_range.mpr (by omega))
        simpa only [show 36 + (i.val - 36) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 38) (Fin 39) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 4
      (intMod1009 (labelZ 7 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 7 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 7 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 7 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    by_cases h_0 : i.val < 12
    ·
      have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
      simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 38) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
    ·
      by_cases h_1 : i.val < 24
      ·
        have h := List.all_eq_true.mp lu_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
        simpa only [show 12 + (i.val - 12) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 38) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
      ·
        by_cases h_2 : i.val < 36
        ·
          have h := List.all_eq_true.mp lu_chk_c2 (i.val - 24) (List.mem_range.mpr (by omega))
          simpa only [show 24 + (i.val - 24) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 38) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
        ·
          have h := List.all_eq_true.mp lu_chk_c3 (i.val - 36) (List.mem_range.mpr (by omega))
          simpa only [show 36 + (i.val - 36) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 38) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 39) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 39 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 7 4 2 1009 where
  n := 4
  N := 39
  R := 38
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
  hw := checkWeightLeN_sound 7 4 2 (9) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -12
  hi := 4
  exponent_bounds := checkExpBoundsN_sound 4 (-12) (4) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [605, 395, 872, 1006, 53, 492, 973, 107, 641, 755, 466, 356, 316, 53, 289, 854, 375, 943, 306, 653, 492, 378, 733, 245, 930, 959, 480, 331, 463, 650, 487, 319, 157, 148, 787, 880, 429, 391, 1]
private theorem kernel0List_len : kernel0List.length = 39 := by decide +kernel
def kernel0 : Fin 39 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 7 4 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker0_c1 : checkKernelSpecChunk 7 4 colsList kernel0List (repSpecsList.drop 20 |>.take 18) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 7 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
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
    have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 18) := by
      have heq : repSpec i = (repSpecsList.drop 20 |>.take 18).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c1 _ hmem)

def poly0 : List Nat := [484, 0, 202, 0, 646, 0, 749, 0, 914, 0, 603, 0, 631, 0, 107, 0, 641]
def poly0Rev : List Nat := [641, 0, 107, 0, 631, 0, 603, 0, 914, 0, 749, 0, 646, 0, 202, 0, 484]
private theorem poly0_acc : topAccumN 4 2 colsList (-12) kernel0List topNat (List.replicate 17 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 16 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end
end Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys0_D.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys0_D.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys0_D.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys0_D.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK7L4D2.Sys0_D.value0_formula
