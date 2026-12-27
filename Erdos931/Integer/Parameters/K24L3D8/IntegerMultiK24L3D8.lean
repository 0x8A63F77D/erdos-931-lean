module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

/-! Frozen multi-system (24,3,8) codes="ig"
(i: 24x25, g: 24x27):
full Need coverage, sparse Markowitz LU pivot checks, ALL kernel vectors verified,
and genuine projective composition via no_centered_of_projective_exclusion. -/
namespace Conjectures.Erdos.P931.IntegerMultiK24L3D8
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
  ⟨16,0,0,by decide⟩,
  ⟨18,0,0,by decide⟩,
  ⟨20,0,0,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨2,2,0,by decide⟩,
  ⟨4,2,0,by decide⟩,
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
  ⟨6,0,2,by decide⟩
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

def pivL : List Nat := [11, 12, 13, 0, 1, 2, 6, 14, 8, 15, 10, 16, 4, 17, 7, 18, 3, 19, 9, 20, 5, 21, 22, 23]
theorem pivL_len : pivL.length = 24 := by decide +kernel
def freeL : List Nat := [24]
def invPivL : List Nat := [3, 4, 5, 16, 12, 20, 6, 14, 8, 18, 10, 0, 1, 2, 7, 9, 11, 13, 15, 17, 19, 21, 22, 23, 24]
theorem pivotMap_ok : checkPivotMap 25 24 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 24 ⊕ Fin 1 ≃ Fin 25 := pivotEquivOfLists 25 24 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [1, 3, 5, 0, 4, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def invRpermL : List Nat := [3, 0, 5, 1, 4, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
theorem rpermMap_ok : checkPermMap 24 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 24) := permOfLists 24 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,30)],
  [(0,30),(1,240)],
  [(0,30),(1,382),(2,421)],
  [(0,512),(3,945)],
  [(0,512),(1,60),(3,945),(4,482)],
  [(0,512),(1,600),(2,862),(3,945),(4,424),(5,120)],
  [(0,512),(1,250),(2,441),(3,945),(4,734),(5,649),(6,754)],
  [(0,648),(1,265),(2,799),(3,162),(4,903),(5,522),(6,245),(7,922)],
  [(0,512),(1,670),(2,385),(3,945),(4,79),(5,983),(6,674),(8,617)],
  [(0,648),(1,506),(2,407),(3,162),(4,229),(5,891),(6,660),(7,857),(8,832),(9,903)],
  [(0,512),(1,384),(2,20),(3,945),(4,358),(5,169),(6,206),(8,531),(10,697)],
  [(0,648),(1,657),(2,157),(3,162),(4,532),(5,71),(6,154),(7,839),(8,875),(9,410),(10,1007),(11,985)],
  [(0,512),(1,768),(2,267),(3,945),(4,57),(5,894),(6,573),(8,813),(10,421),(12,13)],
  [(0,648),(1,1007),(2,146),(3,162),(4,35),(5,156),(6,148),(7,767),(8,913),(9,866),(10,233),(11,778),(12,638),(13,593)],
  [(0,512),(1,292),(2,827),(3,945),(4,670),(5,581),(6,61),(8,948),(10,612),(12,355),(14,637)],
  [(0,648),(1,121),(2,527),(3,162),(4,727),(5,881),(6,533),(7,342),(8,478),(9,691),(10,944),(11,229),(12,994),(13,829),(14,572),(15,810)],
  [(0,512),(1,415),(2,909),(3,945),(4,992),(5,164),(6,187),(8,508),(10,118),(12,35),(14,463),(16,892)],
  [(0,648),(1,219),(2,821),(3,162),(4,874),(5,352),(6,558),(7,642),(8,337),(9,8),(10,426),(11,67),(12,943),(13,217),(14,7),(15,84),(16,436),(17,187)],
  [(0,512),(1,36),(2,416),(3,945),(4,439),(5,690),(6,8),(8,322),(10,973),(12,451),(14,557),(16,638),(18,375)],
  [(0,648),(1,92),(2,767),(3,162),(4,513),(5,861),(6,513),(7,102),(8,323),(9,849),(10,258),(11,69),(12,31),(13,372),(14,372),(15,428),(16,791),(17,411),(18,245),(19,922)],
  [(0,512),(1,918),(2,152),(3,945),(4,898),(5,679),(6,865),(8,504),(10,458),(12,78),(14,218),(16,873),(18,343),(20,570)],
  [(0,694),(1,317),(2,498),(3,662),(4,789),(5,83),(6,968),(7,763),(8,775),(9,287),(10,10),(11,417),(12,34),(13,44),(14,641),(15,796),(16,669),(17,652),(18,721),(19,607),(20,499),(21,369)],
  [(0,694),(1,333),(2,423),(3,662),(4,298),(5,575),(6,399),(7,376),(8,928),(9,506),(10,380),(11,156),(12,729),(13,70),(14,626),(15,780),(16,224),(17,708),(18,234),(19,638),(20,876),(21,702),(22,103)],
  [(0,694),(1,477),(2,325),(3,662),(4,131),(5,895),(6,225),(7,341),(8,433),(9,578),(10,47),(11,573),(12,910),(13,588),(14,14),(15,120),(16,902),(17,303),(18,108),(19,193),(20,178),(21,923),(22,758),(23,325)]
]
private theorem uCols_chk_c0 : ((List.range 24).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 24) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [10, 13, 20, 24]
private theorem topCheck_ok : checkTopListN 24 3 8 (20) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 24 3 8 (20) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 25 := by
  have := (checkTopListN_sound 24 3 8 (20) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 25) :
    columnWeight 24 3 8 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (20) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 24 3 8 (20) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 24 3 8 (20) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-4) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 25) :=
  topIndices Finset.univ 24 3 8 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (20)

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
  [(0,1),(1,1)],
  [(0,1),(1,3),(2,1)],
  [(3,1)],
  [(3,1),(4,1)],
  [(3,1),(4,673),(5,1)],
  [(3,1),(4,2),(5,1000),(6,1)],
  [(0,1),(1,6),(2,5),(6,1001),(7,1)],
  [(3,1),(4,676),(5,974),(6,614),(7,937),(8,1)],
  [(0,1),(1,10),(2,15),(6,133),(7,326),(8,1001),(9,1)],
  [(3,1),(4,5),(5,919),(6,408),(7,276),(8,420),(9,121),(10,1)],
  [(0,1),(1,15),(2,35),(6,772),(7,503),(8,676),(9,904),(10,1001),(11,1)],
  [(3,1),(4,7),(5,820),(6,444),(7,243),(8,317),(9,912),(10,758),(11,777),(12,1)],
  [(0,1),(1,21),(2,70),(6,484),(7,407),(8,491),(9,938),(10,999),(11,839),(12,1001),(13,1)],
  [(3,1),(4,682),(5,659),(6,81),(7,655),(8,129),(9,246),(10,565),(11,1002),(12,733),(13,72),(14,1)],
  [(0,1),(1,28),(2,126),(6,361),(7,683),(8,986),(9,104),(10,525),(11,537),(12,190),(13,12),(14,1001),(15,1)],
  [(3,1),(4,12),(5,415),(6,146),(7,626),(8,551),(9,590),(10,960),(11,274),(12,896),(13,201),(14,549),(15,414),(16,1)],
  [(0,1),(1,36),(2,210),(6,850),(7,632),(8,637),(9,893),(10,392),(11,38),(12,904),(13,691),(14,653),(15,187),(16,1001),(17,1)],
  [(3,1),(4,15),(5,64),(6,830),(7,759),(8,712),(9,787),(10,329),(11,927),(12,808),(13,430),(14,599),(15,658),(16,659),(17,781),(18,1)],
  [(0,1),(1,45),(2,330),(6,423),(7,839),(8,358),(9,833),(10,395),(11,1),(12,599),(13,510),(14,253),(15,204),(16,782),(17,756),(18,1001),(19,1)],
  [(3,1),(4,691),(5,588),(6,631),(7,184),(8,828),(9,223),(10,94),(11,655),(12,577),(13,649),(14,416),(15,248),(16,256),(17,332),(18,295),(19,50),(20,1)],
  [(0,1),(1,55),(2,495),(6,1006),(7,358),(8,439),(9,711),(10,257),(11,696),(12,429),(13,146),(14,708),(15,399),(16,979),(17,575),(18,667),(19,495),(20,1001),(21,1)],
  [(3,1),(4,22),(5,948),(6,354),(7,623),(8,258),(9,602),(10,436),(11,862),(12,583),(13,275),(14,92),(15,49),(16,124),(17,934),(18,941),(19,203),(20,21),(21,349),(22,1)],
  [(0,1),(1,66),(2,715),(6,195),(7,828),(8,963),(9,648),(10,548),(11,857),(12,381),(13,674),(14,273),(15,288),(16,17),(17,833),(18,544),(19,744),(20,841),(21,312),(22,473),(23,1)]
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

def system : MonomialSystem 24 3 8 1009 where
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
  W := 20
  hw := checkWeightLeN_sound 24 3 8 (20) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -4
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 3 (-4) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [908, 140, 700, 333, 201, 427, 360, 780, 556, 644, 637, 607, 776, 927, 361, 50, 39, 171, 865, 572, 59, 1006, 507, 621, 1]
private theorem kernel0List_len : kernel0List.length = 25 := by decide +kernel
def kernel0 : Fin 25 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 24 3 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker0_c1 : checkKernelSpecChunk 24 3 colsList kernel0List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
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

def poly0 : List Nat := [64, 0, 472, 0, 637, 0, 927]
def poly0Rev : List Nat := [927, 0, 637, 0, 472, 0, 64]
private theorem poly0_acc : topAccumN 3 8 colsList (-4) kernel0List topNat (List.replicate 7 0) = poly0 := by decide +kernel
theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 6 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel0List poly0 poly0_acc a b

end Sys0_I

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
  ⟨19,0,0,by decide⟩,
  ⟨21,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨3,2,0,by decide⟩,
  ⟨5,2,0,by decide⟩,
  ⟨0,0,1,by decide⟩,
  ⟨2,0,1,by decide⟩,
  ⟨4,0,1,by decide⟩,
  ⟨6,0,1,by decide⟩,
  ⟨8,0,1,by decide⟩,
  ⟨10,0,1,by decide⟩,
  ⟨12,0,1,by decide⟩,
  ⟨14,0,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨5,0,2,by decide⟩,
  ⟨7,0,2,by decide⟩,
  ⟨0,0,3,by decide⟩
]
theorem colsList_len : colsList.length = 27 := by decide +kernel
def cols (i : Fin 27) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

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

def rowMatrix : Matrix (Fin 24) (Fin 27) ℤ :=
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
  specComb 24 3 3 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 24 3 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 24 3 3 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 24 3 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 24 3 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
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

theorem scaled_sound (r : Fin 24) (j : Fin 27) :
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

def pivL : List Nat := [11, 12, 13, 0, 1, 2, 6, 14, 8, 21, 10, 15, 4, 16, 7, 17, 5, 18, 3, 19, 20, 9, 22, 23]
theorem pivL_len : pivL.length = 24 := by decide +kernel
def freeL : List Nat := [24, 25, 26]
def invPivL : List Nat := [3, 4, 5, 18, 12, 16, 6, 14, 8, 21, 10, 0, 1, 2, 7, 11, 13, 15, 17, 19, 20, 9, 22, 23, 24, 25, 26]
theorem pivotMap_ok : checkPivotMap 27 24 3 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 24 ⊕ Fin 3 ≃ Fin 27 := pivotEquivOfLists 27 24 3 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [1, 3, 5, 0, 4, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def invRpermL : List Nat := [3, 0, 5, 1, 4, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
theorem rpermMap_ok : checkPermMap 24 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 24) := permOfLists 24 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,30)],
  [(0,30),(1,720)],
  [(0,30),(1,137),(2,87)],
  [(0,512),(3,945)],
  [(0,512),(1,180),(3,945),(4,392)],
  [(0,512),(1,791),(2,274),(3,945),(4,102),(5,360)],
  [(0,512),(1,750),(2,187),(3,945),(4,643),(5,938),(6,233)],
  [(0,648),(1,42),(2,429),(3,162),(4,412),(5,29),(6,388),(7,620)],
  [(0,512),(1,1001),(2,916),(3,945),(4,395),(5,931),(6,682),(8,508)],
  [(0,648),(1,276),(2,808),(3,162),(4,547),(5,565),(6,564),(7,714),(8,274),(9,261)],
  [(0,512),(1,143),(2,100),(3,945),(4,781),(5,507),(6,433),(8,743),(10,604)],
  [(0,648),(1,795),(2,968),(3,162),(4,479),(5,557),(6,706),(7,400),(8,851),(9,122),(10,876),(11,422)],
  [(0,512),(1,286),(2,326),(3,945),(4,285),(5,664),(6,984),(8,254),(10,595),(12,169)],
  [(0,648),(1,509),(2,17),(3,162),(4,136),(5,655),(6,584),(7,954),(8,926),(9,13),(10,977),(11,625),(12,957),(13,385)],
  [(0,512),(1,876),(2,99),(3,945),(4,323),(5,734),(6,427),(8,460),(10,678),(12,579),(14,474)],
  [(0,648),(1,962),(2,785),(3,162),(4,642),(5,213),(6,69),(7,828),(8,828),(9,855),(10,646),(11,689),(12,487),(13,799),(14,555),(15,606)],
  [(0,512),(1,736),(2,760),(3,945),(4,454),(5,19),(6,1),(8,500),(10,1002),(12,5),(14,243),(16,715)],
  [(0,648),(1,1003),(2,730),(3,162),(4,175),(5,468),(6,27),(7,324),(8,239),(9,850),(10,325),(11,873),(12,783),(13,315),(14,745),(15,868),(16,874),(17,398)],
  [(0,512),(1,236),(2,509),(3,945),(4,924),(5,492),(6,300),(8,536),(10,289),(12,455),(14,891),(16,29),(18,811)],
  [(0,648),(1,363),(2,617),(3,162),(4,608),(5,625),(6,704),(7,376),(8,400),(9,764),(10,61),(11,732),(12,763),(13,75),(14,387),(15,608),(16,61),(17,732),(18,909),(19,818)],
  [(0,648),(1,657),(2,69),(3,162),(4,334),(5,47),(6,879),(7,458),(8,824),(9,807),(10,292),(11,477),(12,281),(13,345),(14,362),(15,308),(16,725),(17,628),(18,387),(19,608),(20,641)],
  [(0,512),(1,108),(2,62),(3,945),(4,177),(5,52),(6,56),(8,880),(10,613),(12,818),(14,283),(16,756),(18,676),(20,195),(21,687)],
  [(0,694),(1,951),(2,472),(3,662),(4,918),(5,249),(6,722),(7,296),(8,683),(9,736),(10,235),(11,33),(12,806),(13,904),(14,355),(15,711),(16,189),(17,983),(18,881),(19,931),(20,520),(21,512),(22,626)],
  [(0,694),(1,999),(2,97),(3,662),(4,481),(5,716),(6,775),(7,614),(8,209),(9,675),(10,256),(11,33),(12,509),(13,248),(14,596),(15,9),(16,257),(17,703),(18,159),(19,559),(20,717),(21,312),(22,213),(23,892)]
]
private theorem uCols_chk_c0 : ((List.range 24).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 24) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [10, 13, 21, 25, 26]
private theorem topCheck_ok : checkTopListN 24 3 8 (21) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 24 3 8 (21) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 27 := by
  have := (checkTopListN_sound 24 3 8 (21) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 27) :
    columnWeight 24 3 8 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (21) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 24 3 8 (21) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 24 3 8 (21) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-6) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 27) :=
  topIndices Finset.univ 24 3 8 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (21)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 27)) topNat_lt).toFinset := by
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
  [(3,1)],
  [(3,5),(4,1)],
  [(3,3),(4,202),(5,1)],
  [(3,7),(4,810),(5,988),(6,1)],
  [(0,7),(1,14),(2,7),(6,1001),(7,1)],
  [(3,9),(4,6),(5,904),(6,357),(7,328),(8,1)],
  [(0,9),(1,30),(2,27),(6,171),(7,660),(8,1001),(9,1)],
  [(3,11),(4,11),(5,679),(6,497),(7,89),(8,177),(9,296),(10,1)],
  [(0,11),(1,55),(2,77),(6,60),(7,853),(8,602),(9,352),(10,1001),(11,1)],
  [(3,13),(4,220),(5,190),(6,248),(7,520),(8,570),(9,613),(10,162),(11,31),(12,1)],
  [(0,13),(1,91),(2,182),(6,34),(7,310),(8,485),(9,1004),(10,722),(11,286),(12,1001),(13,1)],
  [(3,15),(4,28),(5,268),(6,606),(7,470),(8,215),(9,336),(10,587),(11,600),(12,1001),(13,35),(14,1)],
  [(0,15),(1,140),(2,378),(6,197),(7,468),(8,298),(9,550),(10,349),(11,969),(12,64),(13,132),(14,1001),(15,1)],
  [(3,17),(4,848),(5,670),(6,787),(7,238),(8,256),(9,158),(10,16),(11,677),(12,706),(13,916),(14,824),(15,898),(16,1)],
  [(0,17),(1,204),(2,714),(6,767),(7,730),(8,979),(9,888),(10,881),(11,706),(12,406),(13,334),(14,471),(15,380),(16,1001),(17,1)],
  [(3,19),(4,57),(5,69),(6,379),(7,145),(8,382),(9,945),(10,660),(11,298),(12,560),(13,828),(14,826),(15,83),(16,289),(17,55),(18,1)],
  [(0,19),(1,285),(2,245),(6,1004),(7,959),(8,980),(9,126),(10,774),(11,843),(12,565),(13,845),(14,455),(15,149),(16,715),(17,509),(18,1001),(19,1)],
  [(3,21),(4,77),(5,80),(6,884),(7,383),(8,923),(9,526),(10,1005),(11,735),(12,544),(13,609),(14,986),(15,409),(16,624),(17,369),(18,394),(19,581),(20,1)],
  [(0,21),(1,385),(2,61),(6,1000),(7,398),(8,688),(10,32),(11,918),(12,693),(13,962),(14,184),(15,604),(16,53),(17,82),(18,884),(19,700),(20,4),(21,1)],
  [(3,23),(4,303),(5,205),(6,10),(7,467),(8,323),(9,998),(10,453),(11,361),(12,721),(13,718),(14,881),(15,749),(16,519),(17,298),(18,737),(19,755),(20,760),(21,650),(22,1)],
  [(0,23),(1,506),(2,262),(6,929),(7,869),(8,443),(9,279),(10,412),(11,888),(12,286),(13,566),(14,15),(15,850),(16,893),(17,702),(18,158),(19,730),(20,13),(21,605),(22,137),(23,1)]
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
  by_cases h_0 : i.val < 12
  ·
    have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  ·
    have h := List.all_eq_true.mp lRows_chk_c1 (i.val - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i.val - 12) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 24) (Fin 27) (ZMod 1009) :=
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
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 27) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 27 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 24 3 8 1009 where
  n := 3
  N := 27
  R := 24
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
  W := 21
  hw := checkWeightLeN_sound 24 3 8 (21) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -6
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 3 (-6) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [317, 258, 895, 355, 544, 345, 498, 442, 897, 621, 507, 835, 804, 896, 315, 65, 288, 443, 716, 349, 825, 862, 296, 776, 1, 0, 0]
private theorem kernel0List_len : kernel0List.length = 27 := by decide +kernel
def kernel0 : Fin 27 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 24 3 colsList kernel0List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker0_c1 : checkKernelSpecChunk 24 3 colsList kernel0List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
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

def kernel1List : List Nat := [806, 353, 864, 849, 392, 90, 865, 746, 487, 441, 598, 698, 947, 470, 131, 356, 804, 393, 504, 62, 819, 536, 828, 913, 0, 1, 0]
private theorem kernel1List_len : kernel1List.length = 27 := by decide +kernel
def kernel1 : Fin 27 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
private theorem ker1_c0 : checkKernelSpecChunk 24 3 colsList kernel1List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker1_c1 : checkKernelSpecChunk 24 3 colsList kernel1List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel1List kernel1List_len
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

def kernel2List : List Nat := [701, 928, 199, 763, 378, 567, 793, 464, 613, 464, 830, 315, 219, 665, 724, 301, 780, 996, 837, 1005, 588, 48, 216, 568, 0, 0, 1]
private theorem kernel2List_len : kernel2List.length = 27 := by decide +kernel
def kernel2 : Fin 27 → ZMod 1009 := fun i => (kernel2List.getD i.val 0 : ZMod 1009)
private theorem ker2_c0 : checkKernelSpecChunk 24 3 colsList kernel2List (repSpecsList.drop 0 |>.take 20) = true := by decide +kernel
private theorem ker2_c1 : checkKernelSpecChunk 24 3 colsList kernel2List (repSpecsList.drop 20 |>.take 4) = true := by decide +kernel
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelSpec 24 3 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel2List kernel2List_len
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
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c0 _ hmem)
  ·
    have hmem : repSpec i ∈ (repSpecsList.drop 20 |>.take 4) := by
      have heq : repSpec i = (repSpecsList.drop 20 |>.take 4).getD (i.val - 20) ⟨0,0,0,0,0,0,0⟩ := by
        unfold repSpec
        rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
      exact List.getElem_mem _
    exact Nat.beq_eq.mp (List.all_eq_true.mp ker2_c1 _ hmem)

def poly2 : List Nat := [512, 0, 0, 0, 384, 0, 830, 0, 665]
def poly2Rev : List Nat := [665, 0, 830, 0, 384, 0, 0, 0, 512]
private theorem poly2_acc : topAccumN 3 8 colsList (-6) kernel2List topNat (List.replicate 9 0) = poly2 := by decide +kernel
theorem poly2_rev : poly2.reverse = poly2Rev := by decide +kernel
theorem value2_formula (a b : ZMod 1009) : system.value kernel2 a b = evalHomogFrom poly2 0 8 a b :=
  value_eq_evalHomogN system colsList topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) kernel2List poly2 poly2_acc a b

end Sys1_G

def coverPolysRev : List (List Nat) := [Sys1_G.poly2Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : Sys0_I.system.value Sys0_I.kernel0 1 0 ≠ 0 := by
  rw [Sys0_I.value0_formula, evalHomogFrom_one_zero Sys0_I.poly0 0 6 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 24 3 8 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    rw [show p = Sys1_G.poly2Rev by simpa [coverPolysRev] using hp, ← Sys1_G.poly2_rev] at hne
    refine ⟨Sys1_G.system, Sys1_G.kernel2, Sys1_G.kernel2_ok, ?_⟩
    rw [Sys1_G.value2_formula, show 8 = Sys1_G.poly2.length - 1 by decide]
    rwa [← evalHornerRev_sound Sys1_G.poly2 t]
  · exact ⟨Sys0_I.system, Sys0_I.kernel0, Sys0_I.kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 24) (centeredLabels 3) F G).card ≤ 1)
    (hD : G.M = 8 * F.M) : False :=
  no_centered_of_projective_exclusion 24 3 8 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerMultiK24L3D8

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys0_I.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys0_I.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys0_I.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys0_I.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys0_I.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys1_G.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys1_G.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys1_G.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys1_G.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys1_G.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys1_G.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.Sys1_G.value2_formula
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D8.no_centered
