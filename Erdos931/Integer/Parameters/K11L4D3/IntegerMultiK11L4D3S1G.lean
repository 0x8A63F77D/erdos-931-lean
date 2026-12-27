module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys1_G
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
  ⟨1,2,0,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨3,1,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨5,0,2,by decide⟩,
  ⟨1,1,3,by decide⟩
]
theorem colsList_len : colsList.length = 11 := by decide +kernel
def cols (i : Fin 11) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨6,2,0,0,0,1,1⟩,
  ⟨6,3,0,0,0,1,1⟩,
  ⟨7,2,0,0,0,1,1⟩,
  ⟨7,3,0,0,0,1,1⟩,
  ⟨8,2,0,0,0,1,1⟩,
  ⟨8,3,0,0,0,1,1⟩,
  ⟨9,2,0,0,0,1,1⟩,
  ⟨9,3,0,0,0,1,1⟩,
  ⟨10,2,0,0,0,1,1⟩,
  ⟨10,3,0,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 10 := by decide +kernel
def repSpec (r : Fin 10) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 10) (Fin 11) ℤ :=
  fun r j => specEntry 11 4 3 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 11 then i else 11 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 4, 5, 0, 0, 6, 7, 0, 0, 8, 9]
def jetTable : List Nat := [0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else 1

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 10 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 1 + r) * 1 + dd) 0 - 1 + h) % 10, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 10 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 1 + a.r) * 1 + a.d) 0
  let off := jetTable.getD (((a.r * 1 + a.d) * 1 + pairIdx a.x a.y) * 3 + a.t) 0
  ⟨(base + off) % 10, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 10 × ℚ) :=
  specComb 11 4 3 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 11 4 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 11 4 3 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 11 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 11 4 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 11 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 10) : ZMod 1009 := rowScaleSpec 11 4 3 (repSpec r)
theorem rowScaleVec_ne (r : Fin 10) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 10) (j : Fin 11) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 3
        (intMod1009 (labelZ 11 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 11 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [0, 4, 2, 5, 1, 6, 3, 7, 8, 9]
theorem pivL_len : pivL.length = 10 := by decide +kernel
def freeL : List Nat := [10]
def invPivL : List Nat := [0, 4, 2, 6, 1, 3, 5, 7, 8, 9, 10]
theorem pivotMap_ok : checkPivotMap 11 10 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 10 ⊕ Fin 1 ≃ Fin 11 := pivotEquivOfLists 11 10 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def invRpermL : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
theorem rpermMap_ok : checkPermMap 10 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 10) := permOfLists 10 rpermL invRpermL rpermMap_ok

def uCols : List (List (Nat × Nat)) := [
  [(0,889)],
  [(0,889),(1,695)],
  [(0,98),(2,922)],
  [(0,666),(1,649),(2,373),(3,971)],
  [(0,529),(2,147),(4,421)],
  [(0,646),(1,578),(2,763),(3,842),(4,264),(5,130)],
  [(0,392),(2,960),(4,888),(6,58)],
  [(0,37),(1,888),(2,531),(3,636),(4,82),(5,120),(6,412),(7,284)],
  [(0,148),(1,525),(2,303),(3,209),(4,74),(5,807),(6,328),(7,639),(8,60)],
  [(0,592),(1,82),(2,328),(3,809),(4,228),(5,437),(6,477),(7,641),(8,498),(9,865)]
]
private theorem uCols_chk_c0 : ((List.range 10).all fun off => checkUCol (0 + off) (uCols.getD (0 + off) [])) = true := by decide +kernel
theorem uCols_ok (j : Fin 10) : checkUCol j.val (uCols.getD j.val []) = true := by
  have h := List.all_eq_true.mp uCols_chk_c0 (j.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (j.val - 0) = j.val by omega] using h

def topNat : List Nat := [3, 4, 6, 9, 10]
private theorem topCheck_ok : checkTopListN 11 4 3 (7) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 11 4 3 (7) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 11 := by
  have := (checkTopListN_sound 11 4 3 (7) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 11) :
    columnWeight 11 4 3 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (7) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 11 4 3 (7) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 11 4 3 (7) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-8) (2) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 11) :=
  topIndices Finset.univ 11 4 3 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (7)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 11)) topNat_lt).toFinset := by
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
  [(0,3),(2,8),(3,523),(4,1)],
  [(0,928),(1,3),(2,793),(3,3),(4,982),(5,1)],
  [(0,4),(2,34),(3,336),(4,6),(5,336),(6,1)],
  [(0,901),(1,4),(2,91),(3,25),(4,847),(5,1006),(6,982),(7,1)],
  [(0,5),(2,104),(3,443),(4,21),(5,677),(6,8),(7,416),(8,1)],
  [(0,874),(1,5),(2,219),(3,966),(4,442),(5,138),(6,793),(7,956),(8,148),(9,1)]
]

private theorem lRows_chk_c0 :
    ((List.range 10).all fun off => checkLRow (0 + off) (lRows.getD (0 + off) [])) = true := by decide +kernel
private theorem lu_chk_c0 :
    ((List.range 10).all fun off =>
      let i := 0 + off
      let rs := repSpecsList.getD (rpermL.getD i 10) ⟨0,0,0,0,0,0,0⟩
      checkLUSparseRowAux (intMod1009 (labelZ 11 rs.i)) (intMod1009 (labelZ 4 rs.j))
        (tagModNat 11 rs.i) (tagModNat 4 rs.j) colsList rs (lRows.getD i []) pivL uCols) = true := by decide +kernel

private theorem lRows_ok (i : Fin 10) : checkLRow i.val (lRows.getD i.val []) = true := by
  have h := List.all_eq_true.mp lRows_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
  simpa only [show 0 + (i.val - 0) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 10) (Fin 11) (ZMod 1009) :=
    fun r j => (scaledEntrySpecNat 3
      (intMod1009 (labelZ 11 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
      (tagModNat 11 (repSpec r).i) (tagModNat 4 (repSpec r).j)
      (repSpec r) (cols j) : ZMod 1009)
  apply pivot_nonzero_of_sparse_lu rowMatrix pivot rowScaleVec rowScaleVec_ne S scaled_sound rperm lRows uCols lRows_ok uCols_ok
  intro i j
  have hrow : checkLUSparseRowAux
      (intMod1009 (labelZ 11 (repSpec (rperm i)).i))
      (intMod1009 (labelZ 4 (repSpec (rperm i)).j))
      (tagModNat 11 (repSpec (rperm i)).i)
      (tagModNat 4 (repSpec (rperm i)).j)
      colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols = true := by
    have h := List.all_eq_true.mp lu_chk_c0 (i.val - 0) (List.mem_range.mpr (by omega))
    simpa only [show 0 + (i.val - 0) = i.val by omega, show repSpecsList.getD (rpermL.getD i.val 10) ⟨0,0,0,0,0,0,0⟩ = repSpec (rperm i) from rfl] using h
  have hds := checkLUSparseRowAux_sound _ _ _ _ colsList (repSpec (rperm i)) (lRows.getD i.val []) pivL uCols hrow j.val (by rw [pivL_len]; exact j.isLt)
  rw [← ZMod.natCast_mod, hds]
  change (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 0) _) : ZMod 1009) =
    (scaledEntrySpecNat _ _ _ _ _ _ (colsList.getD (pivL.getD j.val 11) _) : ZMod 1009)
  have hpeq : pivL.getD j.val 0 = pivL.getD j.val 11 := by
    rw [List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt), List.getD_eq_getElem _ _ (by rw [pivL_len]; exact j.isLt)]
  rw [hpeq]

def system : MonomialSystem 11 4 3 1009 where
  n := 3
  N := 11
  R := 10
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
  W := 7
  hw := checkWeightLeN_sound 11 4 3 (7) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -8
  hi := 2
  exponent_bounds := checkExpBoundsN_sound 4 (-8) (2) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)

def kernel0List : List Nat := [611, 997, 884, 81, 509, 105, 1007, 195, 973, 292, 1]
private theorem kernel0List_len : kernel0List.length = 11 := by decide +kernel
def kernel0 : Fin 11 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
private theorem ker0_c0 : checkKernelSpecChunk 11 4 colsList kernel0List (repSpecsList.drop 0 |>.take 10) = true := by decide +kernel
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelSpec 11 4 colsList colsList_len rowMatrix rowScaleVec repSpec scaled_sound kernel0List kernel0List_len
  intro i
  have hmem : repSpec i ∈ (repSpecsList.drop 0 |>.take 10) := by
    have heq : repSpec i = (repSpecsList.drop 0 |>.take 10).getD (i.val - 0) ⟨0,0,0,0,0,0,0⟩ := by
      unfold repSpec
      rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact i.isLt), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega), List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repSpecsList_len]; omega)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp ker0_c0 _ hmem)


end
end Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys1_G

#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys1_G.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys1_G.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys1_G.top_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK11L4D3.Sys1_G.kernel0_ok

