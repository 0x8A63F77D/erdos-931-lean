module
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch36Tables
public import Erdos931.Integer.IntegerDense

@[expose] public section

/-! Frozen ordinary 23+12, integer slope 2: exact original matrix
U = fun r j => intEntry 23 12 (repNeed r) (cols j), full Q row cover
via reflection symmetry, scaled modular pivot/kernel checks in chunks,
Horner coverage of all 1010 projective points. -/
namespace Conjectures.Erdos.P931.IntegerK23L12D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsList : List (Col 3) :=
  [⟨0,0,0,by decide⟩,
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
  ⟨2,2,0,by decide⟩,
  ⟨4,2,0,by decide⟩,
  ⟨6,2,0,by decide⟩,
  ⟨8,2,0,by decide⟩,
  ⟨10,2,0,by decide⟩,
  ⟨12,2,0,by decide⟩,
  ⟨14,2,0,by decide⟩,
  ⟨0,4,0,by decide⟩,
  ⟨2,4,0,by decide⟩,
  ⟨4,4,0,by decide⟩,
  ⟨6,4,0,by decide⟩,
  ⟨8,4,0,by decide⟩,
  ⟨10,4,0,by decide⟩,
  ⟨0,6,0,by decide⟩,
  ⟨2,6,0,by decide⟩,
  ⟨4,6,0,by decide⟩,
  ⟨6,6,0,by decide⟩,
  ⟨0,8,0,by decide⟩,
  ⟨2,8,0,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨4,1,1,by decide⟩,
  ⟨6,1,1,by decide⟩,
  ⟨8,1,1,by decide⟩,
  ⟨10,1,1,by decide⟩,
  ⟨12,1,1,by decide⟩,
  ⟨14,1,1,by decide⟩,
  ⟨16,1,1,by decide⟩,
  ⟨0,3,1,by decide⟩,
  ⟨2,3,1,by decide⟩,
  ⟨4,3,1,by decide⟩,
  ⟨6,3,1,by decide⟩,
  ⟨8,3,1,by decide⟩,
  ⟨10,3,1,by decide⟩,
  ⟨12,3,1,by decide⟩,
  ⟨0,5,1,by decide⟩,
  ⟨2,5,1,by decide⟩,
  ⟨4,5,1,by decide⟩,
  ⟨6,5,1,by decide⟩,
  ⟨8,5,1,by decide⟩,
  ⟨0,7,1,by decide⟩,
  ⟨2,7,1,by decide⟩,
  ⟨4,7,1,by decide⟩,
  ⟨0,9,1,by decide⟩,
  ⟨0,0,2,by decide⟩,
  ⟨2,0,2,by decide⟩,
  ⟨4,0,2,by decide⟩,
  ⟨6,0,2,by decide⟩,
  ⟨8,0,2,by decide⟩,
  ⟨10,0,2,by decide⟩,
  ⟨12,0,2,by decide⟩,
  ⟨14,0,2,by decide⟩,
  ⟨16,0,2,by decide⟩,
  ⟨18,0,2,by decide⟩,
  ⟨0,2,2,by decide⟩,
  ⟨2,2,2,by decide⟩,
  ⟨4,2,2,by decide⟩,
  ⟨6,2,2,by decide⟩,
  ⟨8,2,2,by decide⟩,
  ⟨10,2,2,by decide⟩,
  ⟨12,2,2,by decide⟩,
  ⟨14,2,2,by decide⟩,
  ⟨0,4,2,by decide⟩,
  ⟨2,4,2,by decide⟩,
  ⟨4,4,2,by decide⟩,
  ⟨6,4,2,by decide⟩,
  ⟨8,4,2,by decide⟩,
  ⟨10,4,2,by decide⟩,
  ⟨0,6,2,by decide⟩,
  ⟨2,6,2,by decide⟩,
  ⟨4,6,2,by decide⟩,
  ⟨6,6,2,by decide⟩,
  ⟨0,8,2,by decide⟩,
  ⟨2,8,2,by decide⟩,
  ⟨0,1,3,by decide⟩,
  ⟨2,1,3,by decide⟩,
  ⟨4,1,3,by decide⟩,
  ⟨6,1,3,by decide⟩,
  ⟨8,1,3,by decide⟩,
  ⟨10,1,3,by decide⟩,
  ⟨12,1,3,by decide⟩,
  ⟨14,1,3,by decide⟩,
  ⟨16,1,3,by decide⟩,
  ⟨0,3,3,by decide⟩,
  ⟨2,3,3,by decide⟩,
  ⟨4,3,3,by decide⟩,
  ⟨6,3,3,by decide⟩,
  ⟨8,3,3,by decide⟩,
  ⟨10,3,3,by decide⟩,
  ⟨12,3,3,by decide⟩,
  ⟨0,5,3,by decide⟩,
  ⟨2,5,3,by decide⟩,
  ⟨4,5,3,by decide⟩,
  ⟨6,5,3,by decide⟩,
  ⟨8,5,3,by decide⟩,
  ⟨0,7,3,by decide⟩,
  ⟨2,7,3,by decide⟩,
  ⟨4,7,3,by decide⟩,
  ⟨0,9,3,by decide⟩]
theorem colsList_len : colsList.length = 110 := by decide +kernel
def cols (i : Fin 110) : Col 3 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repNeedsList : List Need :=
  [⟨11,5,1,1,0,0,0⟩,
  ⟨11,4,1,1,0,0,0⟩,
  ⟨11,3,1,1,0,0,0⟩,
  ⟨11,2,1,1,0,0,0⟩,
  ⟨11,1,1,1,0,0,0⟩,
  ⟨11,0,1,1,0,0,0⟩,
  ⟨10,5,1,1,0,0,0⟩,
  ⟨10,4,1,1,0,0,0⟩,
  ⟨10,3,1,1,0,0,0⟩,
  ⟨10,2,1,1,0,0,0⟩,
  ⟨10,1,1,1,0,0,0⟩,
  ⟨10,0,1,1,0,0,0⟩,
  ⟨9,5,1,1,0,0,0⟩,
  ⟨9,4,1,1,0,0,0⟩,
  ⟨9,3,1,1,0,0,0⟩,
  ⟨9,2,1,1,0,0,0⟩,
  ⟨9,1,1,1,0,0,0⟩,
  ⟨9,0,1,1,0,0,0⟩,
  ⟨8,5,1,1,0,0,0⟩,
  ⟨8,4,1,1,0,0,0⟩,
  ⟨8,3,1,1,0,0,0⟩,
  ⟨8,2,1,1,0,0,0⟩,
  ⟨8,1,1,1,0,0,0⟩,
  ⟨8,0,1,1,0,0,0⟩,
  ⟨7,5,1,1,0,0,0⟩,
  ⟨7,4,1,1,0,0,0⟩,
  ⟨7,3,1,1,0,0,0⟩,
  ⟨7,2,1,1,0,0,0⟩,
  ⟨7,1,1,1,0,0,0⟩,
  ⟨7,0,1,1,0,0,0⟩,
  ⟨6,5,1,1,0,0,0⟩,
  ⟨6,4,1,1,0,0,0⟩,
  ⟨6,3,1,1,0,0,0⟩,
  ⟨6,2,1,1,0,0,0⟩,
  ⟨6,1,1,1,0,0,0⟩,
  ⟨6,0,1,1,0,0,0⟩,
  ⟨5,5,1,1,0,0,0⟩,
  ⟨5,4,1,1,0,0,0⟩,
  ⟨5,3,1,1,0,0,0⟩,
  ⟨5,2,1,1,0,0,0⟩,
  ⟨5,1,1,1,0,0,0⟩,
  ⟨5,0,1,1,0,0,0⟩,
  ⟨4,5,1,1,0,0,0⟩,
  ⟨4,4,1,1,0,0,0⟩,
  ⟨4,3,1,1,0,0,0⟩,
  ⟨4,2,1,1,0,0,0⟩,
  ⟨4,1,1,1,0,0,0⟩,
  ⟨4,0,1,1,0,0,0⟩,
  ⟨3,5,1,1,0,0,0⟩,
  ⟨3,4,1,1,0,0,0⟩,
  ⟨3,3,1,1,0,0,0⟩,
  ⟨3,2,1,1,0,0,0⟩,
  ⟨3,1,1,1,0,0,0⟩,
  ⟨3,0,1,1,0,0,0⟩,
  ⟨2,5,1,1,0,0,0⟩,
  ⟨2,4,1,1,0,0,0⟩,
  ⟨2,3,1,1,0,0,0⟩,
  ⟨2,2,1,1,0,0,0⟩,
  ⟨2,1,1,1,0,0,0⟩,
  ⟨2,0,1,1,0,0,0⟩,
  ⟨1,5,1,1,0,0,0⟩,
  ⟨1,4,1,1,0,0,0⟩,
  ⟨1,3,1,1,0,0,0⟩,
  ⟨1,2,1,1,0,0,0⟩,
  ⟨1,1,1,1,0,0,0⟩,
  ⟨1,0,1,1,0,0,0⟩,
  ⟨0,5,1,1,0,0,0⟩,
  ⟨0,4,1,1,0,0,0⟩,
  ⟨0,3,1,1,0,0,0⟩,
  ⟨0,2,1,1,0,0,0⟩,
  ⟨0,1,1,1,0,0,0⟩,
  ⟨0,0,1,1,0,0,0⟩]
private theorem repNeedsList_len : repNeedsList.length = 72 := by decide +kernel
def repNeed (r : Fin 72) : Need := repNeedsList.getD r.val ⟨0, 0, 0, 0, 0, 0, 0⟩

def repTable : List Nat := [71, 70, 69, 68, 67, 66, 66, 67, 68, 69, 70, 71, 65, 64, 63, 62, 61, 60, 60, 61, 62, 63, 64, 65, 59, 58, 57, 56, 55, 54, 54, 55, 56, 57, 58, 59, 53, 52, 51, 50, 49, 48, 48, 49, 50, 51, 52, 53, 47, 46, 45, 44, 43, 42, 42, 43, 44, 45, 46, 47, 41, 40, 39, 38, 37, 36, 36, 37, 38, 39, 40, 41, 35, 34, 33, 32, 31, 30, 30, 31, 32, 33, 34, 35, 29, 28, 27, 26, 25, 24, 24, 25, 26, 27, 28, 29, 23, 22, 21, 20, 19, 18, 18, 19, 20, 21, 22, 23, 17, 16, 15, 14, 13, 12, 12, 13, 14, 15, 16, 17, 11, 10, 9, 8, 7, 6, 6, 7, 8, 9, 10, 11, 5, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 5, 11, 10, 9, 8, 7, 6, 6, 7, 8, 9, 10, 11, 17, 16, 15, 14, 13, 12, 12, 13, 14, 15, 16, 17, 23, 22, 21, 20, 19, 18, 18, 19, 20, 21, 22, 23, 29, 28, 27, 26, 25, 24, 24, 25, 26, 27, 28, 29, 35, 34, 33, 32, 31, 30, 30, 31, 32, 33, 34, 35, 41, 40, 39, 38, 37, 36, 36, 37, 38, 39, 40, 41, 47, 46, 45, 44, 43, 42, 42, 43, 44, 45, 46, 47, 53, 52, 51, 50, 49, 48, 48, 49, 50, 51, 52, 53, 59, 58, 57, 56, 55, 54, 54, 55, 56, 57, 58, 59, 65, 64, 63, 62, 61, 60, 60, 61, 62, 63, 64, 65, 71, 70, 69, 68, 67, 66, 66, 67, 68, 69, 70, 71]
def repOf (i j : ℕ) : Fin 72 := ⟨repTable.getD (i * 12 + j) 0 % 72, Nat.mod_lt _ (by decide)⟩

def rowMatrix : Matrix (Fin 72) (Fin 110) ℤ :=
  fun r j => intEntry 23 12 (repNeed r) (cols j)
def comb (a : Need) : List (Fin 72 × ℚ) := [(repOf a.i a.j, (1 : ℚ))]

private theorem colParities_ok : checkColParities 23 12 colsList = true := by decide +kernel
private theorem repMap_ok : checkRepMap 23 12 repNeed repOf = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 23 12 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_rep 23 12 cols repNeed repOf ?_ repMap_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repNeeds_valid :
    repNeedsList.all (fun a => decide (a.i < 23 ∧ a.j < 12 ∧ a.x = 1 ∧ a.y = 1 ∧ a.r = 0 ∧ a.d = 0 ∧ a.t = 0)) = true := by
  decide +kernel

private theorem repNeed_props (r : Fin 72) :
    (repNeed r).i < 23 ∧ (repNeed r).j < 12 ∧ (repNeed r).x = 1 ∧
    (repNeed r).y = 1 ∧ (repNeed r).r = 0 ∧ (repNeed r).d = 0 ∧ (repNeed r).t = 0 := by
  have hmem : repNeed r ∈ repNeedsList := by
    unfold repNeed
    rw [List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  exact of_decide_eq_true (List.all_eq_true.mp repNeeds_valid _ hmem)

def rowScaleVec (r : Fin 72) : ZMod 1009 := rowScale 23 12 (repNeed r)
private theorem rowScaleVec_ne (r : Fin 72) : rowScaleVec r ≠ 0 := by
  obtain ⟨hi, hj, hx, hy, hr, hd, ht⟩ := repNeed_props r
  exact rowScale_ne_zero hi hj hx hy hr hd ht (by decide) (by decide)

-- scaledRows is defined in IntegerOrdinaryBatch36Tables.
private theorem scaledRows_len : scaledRows.length = 72 := by decide +kernel
private theorem scaledRows_row_len (i : Nat) (hi : i < 72) : (scaledRows.getD i []).length = 110 := by
  have h : scaledRows.all (fun r => Nat.beq r.length 110) = true := by decide +kernel
  have hmem : scaledRows.getD i [] ∈ scaledRows := by
    rw [List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact hi)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp h _ hmem)

private def checkScaledRowsAt : List Need → List (List Nat) → Bool
  | [], [] => true
  | a :: as, vs :: vss =>
    checkScaledRow (intMod1009 (labelZ 23 a.i)) (intMod1009 (labelZ 12 a.j))
      (tagModNat 23 a.i) (tagModNat 12 a.j) colsList vs &&
    checkScaledRowsAt as vss
  | _, _ => false

private theorem checkScaledRowsAt_sound (as : List Need) (vss : List (List Nat))
    (h : checkScaledRowsAt as vss = true) (r : Nat) (hr : r < as.length) (j : Nat) (hj : j < colsList.length) :
    (vss.getD r []).getD j 0 =
      scaledEntryNat (intMod1009 (labelZ 23 (as.getD r ⟨0,0,0,0,0,0,0⟩).i))
        (intMod1009 (labelZ 12 (as.getD r ⟨0,0,0,0,0,0,0⟩).j))
        (tagModNat 23 (as.getD r ⟨0,0,0,0,0,0,0⟩).i)
        (tagModNat 12 (as.getD r ⟨0,0,0,0,0,0,0⟩).j)
        (colsList.getD j ⟨0,0,0,by decide⟩) := by
  induction as generalizing vss r with
  | nil => simp at hr
  | cons a as ih =>
    cases vss with
    | nil => simp [checkScaledRowsAt] at h
    | cons vs vss =>
      simp only [checkScaledRowsAt, Bool.and_eq_true] at h
      cases r with
      | zero => exact checkScaledRow_sound _ _ _ _ colsList vs h.1 j hj
      | succ r => exact ih vss h.2 r (by simpa using hr)

private theorem scaledRows_c0 : checkScaledRowsAt (repNeedsList.drop 0 |>.take 6) (scaledRows.drop 0 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c1 : checkScaledRowsAt (repNeedsList.drop 6 |>.take 6) (scaledRows.drop 6 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c2 : checkScaledRowsAt (repNeedsList.drop 12 |>.take 6) (scaledRows.drop 12 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c3 : checkScaledRowsAt (repNeedsList.drop 18 |>.take 6) (scaledRows.drop 18 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c4 : checkScaledRowsAt (repNeedsList.drop 24 |>.take 6) (scaledRows.drop 24 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c5 : checkScaledRowsAt (repNeedsList.drop 30 |>.take 6) (scaledRows.drop 30 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c6 : checkScaledRowsAt (repNeedsList.drop 36 |>.take 6) (scaledRows.drop 36 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c7 : checkScaledRowsAt (repNeedsList.drop 42 |>.take 6) (scaledRows.drop 42 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c8 : checkScaledRowsAt (repNeedsList.drop 48 |>.take 6) (scaledRows.drop 48 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c9 : checkScaledRowsAt (repNeedsList.drop 54 |>.take 6) (scaledRows.drop 54 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c10 : checkScaledRowsAt (repNeedsList.drop 60 |>.take 6) (scaledRows.drop 60 |>.take 6) = true := by decide +kernel
private theorem scaledRows_c11 : checkScaledRowsAt (repNeedsList.drop 66 |>.take 6) (scaledRows.drop 66 |>.take 6) = true := by decide +kernel

private theorem scaledRows_sound (r : Fin 72) (j : Fin 110) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * ((scaledRows.getD r.val []).getD j.val 0 : ZMod 1009) := by
  obtain ⟨hi, hj, hx, hy, hr, hd, ht⟩ := repNeed_props r
  have heq := intEntry_mod_eq_rowScale_mul (cols j) hi hj hx hy hr hd ht (by decide) (by decide)
  change (intEntry 23 12 (repNeed r) (cols j) : ZMod 1009) = _
  rw [heq]; congr 1
  have hrow : (scaledRows.getD r.val []).getD j.val 0 =
      scaledEntryNat (intMod1009 (labelZ 23 (repNeed r).i))
        (intMod1009 (labelZ 12 (repNeed r).j))
        (tagModNat 23 (repNeed r).i)
        (tagModNat 12 (repNeed r).j) (cols j) := by
    by_cases hs0 : r.val < 6
    · have h := checkScaledRowsAt_sound (repNeedsList.drop 0 |>.take 6) (scaledRows.drop 0 |>.take 6) scaledRows_c0 (r.val - 0) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
      have hg1 : (scaledRows.drop 0 |>.take 6).getD (r.val - 0) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
      have hg2 : (repNeedsList.drop 0 |>.take 6).getD (r.val - 0) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
      rw [hg1, hg2] at h; exact h
    ·
      by_cases hs1 : r.val < 12
      · have h := checkScaledRowsAt_sound (repNeedsList.drop 6 |>.take 6) (scaledRows.drop 6 |>.take 6) scaledRows_c1 (r.val - 6) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
        have hg1 : (scaledRows.drop 6 |>.take 6).getD (r.val - 6) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
        have hg2 : (repNeedsList.drop 6 |>.take 6).getD (r.val - 6) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
        rw [hg1, hg2] at h; exact h
      ·
        by_cases hs2 : r.val < 18
        · have h := checkScaledRowsAt_sound (repNeedsList.drop 12 |>.take 6) (scaledRows.drop 12 |>.take 6) scaledRows_c2 (r.val - 12) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
          have hg1 : (scaledRows.drop 12 |>.take 6).getD (r.val - 12) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
          have hg2 : (repNeedsList.drop 12 |>.take 6).getD (r.val - 12) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
          rw [hg1, hg2] at h; exact h
        ·
          by_cases hs3 : r.val < 24
          · have h := checkScaledRowsAt_sound (repNeedsList.drop 18 |>.take 6) (scaledRows.drop 18 |>.take 6) scaledRows_c3 (r.val - 18) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
            have hg1 : (scaledRows.drop 18 |>.take 6).getD (r.val - 18) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
            have hg2 : (repNeedsList.drop 18 |>.take 6).getD (r.val - 18) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
            rw [hg1, hg2] at h; exact h
          ·
            by_cases hs4 : r.val < 30
            · have h := checkScaledRowsAt_sound (repNeedsList.drop 24 |>.take 6) (scaledRows.drop 24 |>.take 6) scaledRows_c4 (r.val - 24) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
              have hg1 : (scaledRows.drop 24 |>.take 6).getD (r.val - 24) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
              have hg2 : (repNeedsList.drop 24 |>.take 6).getD (r.val - 24) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
              rw [hg1, hg2] at h; exact h
            ·
              by_cases hs5 : r.val < 36
              · have h := checkScaledRowsAt_sound (repNeedsList.drop 30 |>.take 6) (scaledRows.drop 30 |>.take 6) scaledRows_c5 (r.val - 30) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
                have hg1 : (scaledRows.drop 30 |>.take 6).getD (r.val - 30) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
                have hg2 : (repNeedsList.drop 30 |>.take 6).getD (r.val - 30) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
                rw [hg1, hg2] at h; exact h
              ·
                by_cases hs6 : r.val < 42
                · have h := checkScaledRowsAt_sound (repNeedsList.drop 36 |>.take 6) (scaledRows.drop 36 |>.take 6) scaledRows_c6 (r.val - 36) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
                  have hg1 : (scaledRows.drop 36 |>.take 6).getD (r.val - 36) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
                  have hg2 : (repNeedsList.drop 36 |>.take 6).getD (r.val - 36) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
                  rw [hg1, hg2] at h; exact h
                ·
                  by_cases hs7 : r.val < 48
                  · have h := checkScaledRowsAt_sound (repNeedsList.drop 42 |>.take 6) (scaledRows.drop 42 |>.take 6) scaledRows_c7 (r.val - 42) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
                    have hg1 : (scaledRows.drop 42 |>.take 6).getD (r.val - 42) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
                    have hg2 : (repNeedsList.drop 42 |>.take 6).getD (r.val - 42) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
                    rw [hg1, hg2] at h; exact h
                  ·
                    by_cases hs8 : r.val < 54
                    · have h := checkScaledRowsAt_sound (repNeedsList.drop 48 |>.take 6) (scaledRows.drop 48 |>.take 6) scaledRows_c8 (r.val - 48) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
                      have hg1 : (scaledRows.drop 48 |>.take 6).getD (r.val - 48) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
                      have hg2 : (repNeedsList.drop 48 |>.take 6).getD (r.val - 48) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
                      rw [hg1, hg2] at h; exact h
                    ·
                      by_cases hs9 : r.val < 60
                      · have h := checkScaledRowsAt_sound (repNeedsList.drop 54 |>.take 6) (scaledRows.drop 54 |>.take 6) scaledRows_c9 (r.val - 54) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
                        have hg1 : (scaledRows.drop 54 |>.take 6).getD (r.val - 54) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
                        have hg2 : (repNeedsList.drop 54 |>.take 6).getD (r.val - 54) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
                        rw [hg1, hg2] at h; exact h
                      ·
                        by_cases hs10 : r.val < 66
                        · have h := checkScaledRowsAt_sound (repNeedsList.drop 60 |>.take 6) (scaledRows.drop 60 |>.take 6) scaledRows_c10 (r.val - 60) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
                          have hg1 : (scaledRows.drop 60 |>.take 6).getD (r.val - 60) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
                          have hg2 : (repNeedsList.drop 60 |>.take 6).getD (r.val - 60) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
                          rw [hg1, hg2] at h; exact h
                        ·
                          have h := checkScaledRowsAt_sound (repNeedsList.drop 66 |>.take 6) (scaledRows.drop 66 |>.take 6) scaledRows_c11 (r.val - 66) (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega) j.val (by rw [colsList_len]; exact j.isLt)
                          have hg1 : (scaledRows.drop 66 |>.take 6).getD (r.val - 66) [] = scaledRows.getD r.val [] := by rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, scaledRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [scaledRows_len]; exact r.isLt)]; congr 1; omega
                          have hg2 : (repNeedsList.drop 66 |>.take 6).getD (r.val - 66) ⟨0,0,0,0,0,0,0⟩ = repNeed r := by unfold repNeed; rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, repNeedsList_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [repNeedsList_len]; exact r.isLt)]; congr 1; omega
                          rw [hg1, hg2] at h; exact h
  have hrep : repNeed r = ⟨(repNeed r).i, (repNeed r).j, 1, 1, 0, 0, 0⟩ := by
    cases h : repNeed r; simp only [h] at hx hy hr hd ht; subst hx hy hr hd ht; rfl
  rw [hrow, scaledEntryNat_sound, ← hrep]

def pivot : Fin 72 ⊕ Fin 38 ≃ Fin 110 := finSumFinEquiv
-- pivCols is defined in IntegerOrdinaryBatch36Tables.
-- invRows is defined in IntegerOrdinaryBatch36Tables.
private theorem invRows_len : invRows.length = 72 := by decide +kernel
private theorem invRows_row_len (i : Nat) (hi : i < 72) : (invRows.getD i []).length = 72 := by
  have h : invRows.all (fun r => Nat.beq r.length 72) = true := by decide +kernel
  have hmem : invRows.getD i [] ∈ invRows := by
    rw [List.getD_eq_getElem _ _ (by rw [invRows_len]; exact hi)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp h _ hmem)
private theorem pivCols_ok : checkColTranspose 72 scaledRows pivCols = true := by decide +kernel
private theorem pivCols_len : pivCols.length = 72 := (checkColTranspose_sound scaledRows pivCols pivCols_ok).1
private theorem pivCols_row_len (j : Nat) (hj : j < 72) : (pivCols.getD j []).length = 72 :=
  (checkColTranspose_sound scaledRows pivCols pivCols_ok).2.1 j hj
private theorem pivCols_get (j : Nat) (hj : j < 72) (i : Nat) (hi : i < 72) :
    (pivCols.getD j []).getD i 0 = (scaledRows.getD i []).getD j 0 :=
  (checkColTranspose_sound scaledRows pivCols pivCols_ok).2.2 j hj i hi

private theorem inv_full : checkInvChunk pivCols invRows 0 = true :=
  IntegerDense.full_inv (by decide +kernel)

private theorem inv_c0 : checkInvChunk pivCols (invRows.drop 0 |>.take 4) 0 = true :=
  IntegerDense.inv_range inv_full 0 4
private theorem inv_c1 : checkInvChunk pivCols (invRows.drop 4 |>.take 4) 4 = true :=
  IntegerDense.inv_range inv_full 4 4
private theorem inv_c2 : checkInvChunk pivCols (invRows.drop 8 |>.take 4) 8 = true :=
  IntegerDense.inv_range inv_full 8 4
private theorem inv_c3 : checkInvChunk pivCols (invRows.drop 12 |>.take 4) 12 = true :=
  IntegerDense.inv_range inv_full 12 4
private theorem inv_c4 : checkInvChunk pivCols (invRows.drop 16 |>.take 4) 16 = true :=
  IntegerDense.inv_range inv_full 16 4
private theorem inv_c5 : checkInvChunk pivCols (invRows.drop 20 |>.take 4) 20 = true :=
  IntegerDense.inv_range inv_full 20 4
private theorem inv_c6 : checkInvChunk pivCols (invRows.drop 24 |>.take 4) 24 = true :=
  IntegerDense.inv_range inv_full 24 4
private theorem inv_c7 : checkInvChunk pivCols (invRows.drop 28 |>.take 4) 28 = true :=
  IntegerDense.inv_range inv_full 28 4
private theorem inv_c8 : checkInvChunk pivCols (invRows.drop 32 |>.take 4) 32 = true :=
  IntegerDense.inv_range inv_full 32 4
private theorem inv_c9 : checkInvChunk pivCols (invRows.drop 36 |>.take 4) 36 = true :=
  IntegerDense.inv_range inv_full 36 4
private theorem inv_c10 : checkInvChunk pivCols (invRows.drop 40 |>.take 4) 40 = true :=
  IntegerDense.inv_range inv_full 40 4
private theorem inv_c11 : checkInvChunk pivCols (invRows.drop 44 |>.take 4) 44 = true :=
  IntegerDense.inv_range inv_full 44 4
private theorem inv_c12 : checkInvChunk pivCols (invRows.drop 48 |>.take 4) 48 = true :=
  IntegerDense.inv_range inv_full 48 4
private theorem inv_c13 : checkInvChunk pivCols (invRows.drop 52 |>.take 4) 52 = true :=
  IntegerDense.inv_range inv_full 52 4
private theorem inv_c14 : checkInvChunk pivCols (invRows.drop 56 |>.take 4) 56 = true :=
  IntegerDense.inv_range inv_full 56 4
private theorem inv_c15 : checkInvChunk pivCols (invRows.drop 60 |>.take 4) 60 = true :=
  IntegerDense.inv_range inv_full 60 4
private theorem inv_c16 : checkInvChunk pivCols (invRows.drop 64 |>.take 4) 64 = true :=
  IntegerDense.inv_range inv_full 64 4
private theorem inv_c17 : checkInvChunk pivCols (invRows.drop 68 |>.take 4) 68 = true :=
  IntegerDense.inv_range inv_full 68 4

private theorem inv_dot (i j : Fin 72) :
    dotNat (invRows.getD i.val []) (pivCols.getD j.val []) % 1009 = if j.val = i.val then 1 else 0 := by
    by_cases h0 : i.val < 4
    · have h := checkInvChunk_sound pivCols (invRows.drop 0 |>.take 4) 0 inv_c0 (i.val - 0) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
      have hget : (invRows.drop 0 |>.take 4).getD (i.val - 0) [] = invRows.getD i.val [] := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
        congr 1; omega
      rw [hget] at h
      simpa only [show 0 + (i.val - 0) = i.val by omega] using h
    ·
      by_cases h1 : i.val < 8
      · have h := checkInvChunk_sound pivCols (invRows.drop 4 |>.take 4) 4 inv_c1 (i.val - 4) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
        have hget : (invRows.drop 4 |>.take 4).getD (i.val - 4) [] = invRows.getD i.val [] := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
          congr 1; omega
        rw [hget] at h
        simpa only [show 4 + (i.val - 4) = i.val by omega] using h
      ·
        by_cases h2 : i.val < 12
        · have h := checkInvChunk_sound pivCols (invRows.drop 8 |>.take 4) 8 inv_c2 (i.val - 8) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
          have hget : (invRows.drop 8 |>.take 4).getD (i.val - 8) [] = invRows.getD i.val [] := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
            congr 1; omega
          rw [hget] at h
          simpa only [show 8 + (i.val - 8) = i.val by omega] using h
        ·
          by_cases h3 : i.val < 16
          · have h := checkInvChunk_sound pivCols (invRows.drop 12 |>.take 4) 12 inv_c3 (i.val - 12) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
            have hget : (invRows.drop 12 |>.take 4).getD (i.val - 12) [] = invRows.getD i.val [] := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
              congr 1; omega
            rw [hget] at h
            simpa only [show 12 + (i.val - 12) = i.val by omega] using h
          ·
            by_cases h4 : i.val < 20
            · have h := checkInvChunk_sound pivCols (invRows.drop 16 |>.take 4) 16 inv_c4 (i.val - 16) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
              have hget : (invRows.drop 16 |>.take 4).getD (i.val - 16) [] = invRows.getD i.val [] := by
                rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                congr 1; omega
              rw [hget] at h
              simpa only [show 16 + (i.val - 16) = i.val by omega] using h
            ·
              by_cases h5 : i.val < 24
              · have h := checkInvChunk_sound pivCols (invRows.drop 20 |>.take 4) 20 inv_c5 (i.val - 20) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                have hget : (invRows.drop 20 |>.take 4).getD (i.val - 20) [] = invRows.getD i.val [] := by
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                  congr 1; omega
                rw [hget] at h
                simpa only [show 20 + (i.val - 20) = i.val by omega] using h
              ·
                by_cases h6 : i.val < 28
                · have h := checkInvChunk_sound pivCols (invRows.drop 24 |>.take 4) 24 inv_c6 (i.val - 24) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                  have hget : (invRows.drop 24 |>.take 4).getD (i.val - 24) [] = invRows.getD i.val [] := by
                    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                    congr 1; omega
                  rw [hget] at h
                  simpa only [show 24 + (i.val - 24) = i.val by omega] using h
                ·
                  by_cases h7 : i.val < 32
                  · have h := checkInvChunk_sound pivCols (invRows.drop 28 |>.take 4) 28 inv_c7 (i.val - 28) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                    have hget : (invRows.drop 28 |>.take 4).getD (i.val - 28) [] = invRows.getD i.val [] := by
                      rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                      congr 1; omega
                    rw [hget] at h
                    simpa only [show 28 + (i.val - 28) = i.val by omega] using h
                  ·
                    by_cases h8 : i.val < 36
                    · have h := checkInvChunk_sound pivCols (invRows.drop 32 |>.take 4) 32 inv_c8 (i.val - 32) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                      have hget : (invRows.drop 32 |>.take 4).getD (i.val - 32) [] = invRows.getD i.val [] := by
                        rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                        congr 1; omega
                      rw [hget] at h
                      simpa only [show 32 + (i.val - 32) = i.val by omega] using h
                    ·
                      by_cases h9 : i.val < 40
                      · have h := checkInvChunk_sound pivCols (invRows.drop 36 |>.take 4) 36 inv_c9 (i.val - 36) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                        have hget : (invRows.drop 36 |>.take 4).getD (i.val - 36) [] = invRows.getD i.val [] := by
                          rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                          congr 1; omega
                        rw [hget] at h
                        simpa only [show 36 + (i.val - 36) = i.val by omega] using h
                      ·
                        by_cases h10 : i.val < 44
                        · have h := checkInvChunk_sound pivCols (invRows.drop 40 |>.take 4) 40 inv_c10 (i.val - 40) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                          have hget : (invRows.drop 40 |>.take 4).getD (i.val - 40) [] = invRows.getD i.val [] := by
                            rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                            congr 1; omega
                          rw [hget] at h
                          simpa only [show 40 + (i.val - 40) = i.val by omega] using h
                        ·
                          by_cases h11 : i.val < 48
                          · have h := checkInvChunk_sound pivCols (invRows.drop 44 |>.take 4) 44 inv_c11 (i.val - 44) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                            have hget : (invRows.drop 44 |>.take 4).getD (i.val - 44) [] = invRows.getD i.val [] := by
                              rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                              congr 1; omega
                            rw [hget] at h
                            simpa only [show 44 + (i.val - 44) = i.val by omega] using h
                          ·
                            by_cases h12 : i.val < 52
                            · have h := checkInvChunk_sound pivCols (invRows.drop 48 |>.take 4) 48 inv_c12 (i.val - 48) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                              have hget : (invRows.drop 48 |>.take 4).getD (i.val - 48) [] = invRows.getD i.val [] := by
                                rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                                congr 1; omega
                              rw [hget] at h
                              simpa only [show 48 + (i.val - 48) = i.val by omega] using h
                            ·
                              by_cases h13 : i.val < 56
                              · have h := checkInvChunk_sound pivCols (invRows.drop 52 |>.take 4) 52 inv_c13 (i.val - 52) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                                have hget : (invRows.drop 52 |>.take 4).getD (i.val - 52) [] = invRows.getD i.val [] := by
                                  rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                                  congr 1; omega
                                rw [hget] at h
                                simpa only [show 52 + (i.val - 52) = i.val by omega] using h
                              ·
                                by_cases h14 : i.val < 60
                                · have h := checkInvChunk_sound pivCols (invRows.drop 56 |>.take 4) 56 inv_c14 (i.val - 56) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                                  have hget : (invRows.drop 56 |>.take 4).getD (i.val - 56) [] = invRows.getD i.val [] := by
                                    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                                    congr 1; omega
                                  rw [hget] at h
                                  simpa only [show 56 + (i.val - 56) = i.val by omega] using h
                                ·
                                  by_cases h15 : i.val < 64
                                  · have h := checkInvChunk_sound pivCols (invRows.drop 60 |>.take 4) 60 inv_c15 (i.val - 60) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                                    have hget : (invRows.drop 60 |>.take 4).getD (i.val - 60) [] = invRows.getD i.val [] := by
                                      rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                                      congr 1; omega
                                    rw [hget] at h
                                    simpa only [show 60 + (i.val - 60) = i.val by omega] using h
                                  ·
                                    by_cases h16 : i.val < 68
                                    · have h := checkInvChunk_sound pivCols (invRows.drop 64 |>.take 4) 64 inv_c16 (i.val - 64) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                                      have hget : (invRows.drop 64 |>.take 4).getD (i.val - 64) [] = invRows.getD i.val [] := by
                                        rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                                        congr 1; omega
                                      rw [hget] at h
                                      simpa only [show 64 + (i.val - 64) = i.val by omega] using h
                                    ·
                                      have h := checkInvChunk_sound pivCols (invRows.drop 68 |>.take 4) 68 inv_c17 (i.val - 68) (by rw [List.length_take, List.length_drop, invRows_len]; omega) j.val (by rw [pivCols_len]; exact j.isLt)
                                      have hget : (invRows.drop 68 |>.take 4).getD (i.val - 68) [] = invRows.getD i.val [] := by
                                        rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, invRows_len]; omega), List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [invRows_len]; exact i.isLt)]
                                        congr 1; omega
                                      rw [hget] at h
                                      simpa only [show 68 + (i.val - 68) = i.val by omega] using h

theorem pivot_nonzero_ok : ((pivotBlock rowMatrix pivot).det : ZMod 1009) ≠ 0 := by
  let S : Matrix (Fin 72) (Fin 110) (ZMod 1009) :=
    fun r j => ((scaledRows.getD r.val []).getD j.val 0 : ZMod 1009)
  let inv : Matrix (Fin 72) (Fin 72) (ZMod 1009) :=
    fun i k => ((invRows.getD i.val []).getD k.val 0 : ZMod 1009)
  apply pivot_nonzero_of_scaled rowMatrix pivot rowScaleVec rowScaleVec_ne S scaledRows_sound inv
  ext i j
  change (∑ k : Fin 72, ((invRows.getD i.val []).getD k.val 0 : ZMod 1009) *
    ((scaledRows.getD k.val []).getD (pivot (Sum.inl j)).val 0 : ZMod 1009)) =
    (1 : Matrix (Fin 72) (Fin 72) (ZMod 1009)) i j
  have hpiv : ∀ k : Fin 72,
      (scaledRows.getD k.val []).getD (pivot (Sum.inl j)).val 0 = (pivCols.getD j.val []).getD k.val 0 := by
    intro k
    have hjval : (pivot (Sum.inl j)).val = j.val := rfl
    rw [hjval]
    exact (pivCols_get j.val j.isLt k.val k.isLt).symm
  simp_rw [hpiv]
  rw [← dotNat_sound_len (invRows.getD i.val []) (pivCols.getD j.val [])
    (invRows_row_len i.val i.isLt) (pivCols_row_len j.val j.isLt)]
  rw [← ZMod.natCast_mod, inv_dot i j]
  by_cases h : i = j
  · subst h; simp
  · have hne : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
    simp [h, hne]

-- kernelList is defined in IntegerOrdinaryBatch36Tables.
private theorem kernelList_len : kernelList.length = 38 := by decide +kernel
private theorem kernelList_row_len (i : Nat) (hi : i < 38) : (kernelList.getD i []).length = 110 := by
  have h : kernelList.all (fun r => Nat.beq r.length 110) = true := by decide +kernel
  have hmem : kernelList.getD i [] ∈ kernelList := by
    rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; exact hi)]
    exact List.getElem_mem _
  exact Nat.beq_eq.mp (List.all_eq_true.mp h _ hmem)

def kernel0 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 0 []).getD i.val 0 : ZMod 1009)
def kernel1 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 1 []).getD i.val 0 : ZMod 1009)
def kernel2 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 2 []).getD i.val 0 : ZMod 1009)
def kernel3 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 3 []).getD i.val 0 : ZMod 1009)
def kernel4 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 4 []).getD i.val 0 : ZMod 1009)
def kernel5 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 5 []).getD i.val 0 : ZMod 1009)
def kernel6 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 6 []).getD i.val 0 : ZMod 1009)
def kernel7 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 7 []).getD i.val 0 : ZMod 1009)
def kernel8 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 8 []).getD i.val 0 : ZMod 1009)
def kernel9 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 9 []).getD i.val 0 : ZMod 1009)
def kernel10 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 10 []).getD i.val 0 : ZMod 1009)
def kernel11 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 11 []).getD i.val 0 : ZMod 1009)
def kernel12 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 12 []).getD i.val 0 : ZMod 1009)
def kernel13 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 13 []).getD i.val 0 : ZMod 1009)
def kernel14 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 14 []).getD i.val 0 : ZMod 1009)
def kernel15 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 15 []).getD i.val 0 : ZMod 1009)
def kernel16 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 16 []).getD i.val 0 : ZMod 1009)
def kernel17 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 17 []).getD i.val 0 : ZMod 1009)
def kernel18 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 18 []).getD i.val 0 : ZMod 1009)
def kernel19 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 19 []).getD i.val 0 : ZMod 1009)
def kernel20 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 20 []).getD i.val 0 : ZMod 1009)
def kernel21 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 21 []).getD i.val 0 : ZMod 1009)
def kernel22 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 22 []).getD i.val 0 : ZMod 1009)
def kernel23 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 23 []).getD i.val 0 : ZMod 1009)
def kernel24 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 24 []).getD i.val 0 : ZMod 1009)
def kernel25 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 25 []).getD i.val 0 : ZMod 1009)
def kernel26 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 26 []).getD i.val 0 : ZMod 1009)
def kernel27 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 27 []).getD i.val 0 : ZMod 1009)
def kernel28 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 28 []).getD i.val 0 : ZMod 1009)
def kernel29 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 29 []).getD i.val 0 : ZMod 1009)
def kernel30 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 30 []).getD i.val 0 : ZMod 1009)
def kernel31 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 31 []).getD i.val 0 : ZMod 1009)
def kernel32 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 32 []).getD i.val 0 : ZMod 1009)
def kernel33 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 33 []).getD i.val 0 : ZMod 1009)
def kernel34 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 34 []).getD i.val 0 : ZMod 1009)
def kernel35 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 35 []).getD i.val 0 : ZMod 1009)
def kernel36 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 36 []).getD i.val 0 : ZMod 1009)
def kernel37 : Fin 110 → ZMod 1009 := fun i => ((kernelList.getD 37 []).getD i.val 0 : ZMod 1009)
private theorem kernel_full : checkKernelChunk scaledRows kernelList = true :=
  IntegerDense.full_kernel (by decide +kernel)

private theorem kernel_c0 : checkKernelChunk scaledRows (kernelList.drop 0 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 0 4
private theorem kernel_c1 : checkKernelChunk scaledRows (kernelList.drop 4 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 4 4
private theorem kernel_c2 : checkKernelChunk scaledRows (kernelList.drop 8 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 8 4
private theorem kernel_c3 : checkKernelChunk scaledRows (kernelList.drop 12 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 12 4
private theorem kernel_c4 : checkKernelChunk scaledRows (kernelList.drop 16 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 16 4
private theorem kernel_c5 : checkKernelChunk scaledRows (kernelList.drop 20 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 20 4
private theorem kernel_c6 : checkKernelChunk scaledRows (kernelList.drop 24 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 24 4
private theorem kernel_c7 : checkKernelChunk scaledRows (kernelList.drop 28 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 28 4
private theorem kernel_c8 : checkKernelChunk scaledRows (kernelList.drop 32 |>.take 4) = true :=
  IntegerDense.kernel_range kernel_full 32 4
private theorem kernel_c9 : checkKernelChunk scaledRows (kernelList.drop 36 |>.take 2) = true :=
  IntegerDense.kernel_range kernel_full 36 2
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 0 []) (kernelList_row_len 0 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 0 [] ∈ (kernelList.drop 0 |>.take 4) := by
    have : kernelList.getD 0 [] = (kernelList.drop 0 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c0 _ hmem
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 1 []) (kernelList_row_len 1 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 1 [] ∈ (kernelList.drop 0 |>.take 4) := by
    have : kernelList.getD 1 [] = (kernelList.drop 0 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c0 _ hmem
theorem kernel2_ok : reduceMat 1009 rowMatrix *ᵥ kernel2 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 2 []) (kernelList_row_len 2 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 2 [] ∈ (kernelList.drop 0 |>.take 4) := by
    have : kernelList.getD 2 [] = (kernelList.drop 0 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c0 _ hmem
theorem kernel3_ok : reduceMat 1009 rowMatrix *ᵥ kernel3 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 3 []) (kernelList_row_len 3 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 3 [] ∈ (kernelList.drop 0 |>.take 4) := by
    have : kernelList.getD 3 [] = (kernelList.drop 0 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c0 _ hmem
theorem kernel4_ok : reduceMat 1009 rowMatrix *ᵥ kernel4 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 4 []) (kernelList_row_len 4 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 4 [] ∈ (kernelList.drop 4 |>.take 4) := by
    have : kernelList.getD 4 [] = (kernelList.drop 4 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c1 _ hmem
theorem kernel5_ok : reduceMat 1009 rowMatrix *ᵥ kernel5 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 5 []) (kernelList_row_len 5 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 5 [] ∈ (kernelList.drop 4 |>.take 4) := by
    have : kernelList.getD 5 [] = (kernelList.drop 4 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c1 _ hmem
theorem kernel6_ok : reduceMat 1009 rowMatrix *ᵥ kernel6 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 6 []) (kernelList_row_len 6 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 6 [] ∈ (kernelList.drop 4 |>.take 4) := by
    have : kernelList.getD 6 [] = (kernelList.drop 4 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c1 _ hmem
theorem kernel7_ok : reduceMat 1009 rowMatrix *ᵥ kernel7 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 7 []) (kernelList_row_len 7 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 7 [] ∈ (kernelList.drop 4 |>.take 4) := by
    have : kernelList.getD 7 [] = (kernelList.drop 4 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c1 _ hmem
theorem kernel8_ok : reduceMat 1009 rowMatrix *ᵥ kernel8 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 8 []) (kernelList_row_len 8 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 8 [] ∈ (kernelList.drop 8 |>.take 4) := by
    have : kernelList.getD 8 [] = (kernelList.drop 8 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c2 _ hmem
theorem kernel9_ok : reduceMat 1009 rowMatrix *ᵥ kernel9 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 9 []) (kernelList_row_len 9 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 9 [] ∈ (kernelList.drop 8 |>.take 4) := by
    have : kernelList.getD 9 [] = (kernelList.drop 8 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c2 _ hmem
theorem kernel10_ok : reduceMat 1009 rowMatrix *ᵥ kernel10 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 10 []) (kernelList_row_len 10 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 10 [] ∈ (kernelList.drop 8 |>.take 4) := by
    have : kernelList.getD 10 [] = (kernelList.drop 8 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c2 _ hmem
theorem kernel11_ok : reduceMat 1009 rowMatrix *ᵥ kernel11 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 11 []) (kernelList_row_len 11 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 11 [] ∈ (kernelList.drop 8 |>.take 4) := by
    have : kernelList.getD 11 [] = (kernelList.drop 8 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c2 _ hmem
theorem kernel12_ok : reduceMat 1009 rowMatrix *ᵥ kernel12 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 12 []) (kernelList_row_len 12 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 12 [] ∈ (kernelList.drop 12 |>.take 4) := by
    have : kernelList.getD 12 [] = (kernelList.drop 12 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c3 _ hmem
theorem kernel13_ok : reduceMat 1009 rowMatrix *ᵥ kernel13 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 13 []) (kernelList_row_len 13 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 13 [] ∈ (kernelList.drop 12 |>.take 4) := by
    have : kernelList.getD 13 [] = (kernelList.drop 12 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c3 _ hmem
theorem kernel14_ok : reduceMat 1009 rowMatrix *ᵥ kernel14 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 14 []) (kernelList_row_len 14 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 14 [] ∈ (kernelList.drop 12 |>.take 4) := by
    have : kernelList.getD 14 [] = (kernelList.drop 12 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c3 _ hmem
theorem kernel15_ok : reduceMat 1009 rowMatrix *ᵥ kernel15 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 15 []) (kernelList_row_len 15 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 15 [] ∈ (kernelList.drop 12 |>.take 4) := by
    have : kernelList.getD 15 [] = (kernelList.drop 12 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c3 _ hmem
theorem kernel16_ok : reduceMat 1009 rowMatrix *ᵥ kernel16 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 16 []) (kernelList_row_len 16 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 16 [] ∈ (kernelList.drop 16 |>.take 4) := by
    have : kernelList.getD 16 [] = (kernelList.drop 16 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c4 _ hmem
theorem kernel17_ok : reduceMat 1009 rowMatrix *ᵥ kernel17 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 17 []) (kernelList_row_len 17 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 17 [] ∈ (kernelList.drop 16 |>.take 4) := by
    have : kernelList.getD 17 [] = (kernelList.drop 16 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c4 _ hmem
theorem kernel18_ok : reduceMat 1009 rowMatrix *ᵥ kernel18 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 18 []) (kernelList_row_len 18 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 18 [] ∈ (kernelList.drop 16 |>.take 4) := by
    have : kernelList.getD 18 [] = (kernelList.drop 16 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c4 _ hmem
theorem kernel19_ok : reduceMat 1009 rowMatrix *ᵥ kernel19 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 19 []) (kernelList_row_len 19 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 19 [] ∈ (kernelList.drop 16 |>.take 4) := by
    have : kernelList.getD 19 [] = (kernelList.drop 16 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c4 _ hmem
theorem kernel20_ok : reduceMat 1009 rowMatrix *ᵥ kernel20 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 20 []) (kernelList_row_len 20 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 20 [] ∈ (kernelList.drop 20 |>.take 4) := by
    have : kernelList.getD 20 [] = (kernelList.drop 20 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c5 _ hmem
theorem kernel21_ok : reduceMat 1009 rowMatrix *ᵥ kernel21 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 21 []) (kernelList_row_len 21 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 21 [] ∈ (kernelList.drop 20 |>.take 4) := by
    have : kernelList.getD 21 [] = (kernelList.drop 20 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c5 _ hmem
theorem kernel22_ok : reduceMat 1009 rowMatrix *ᵥ kernel22 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 22 []) (kernelList_row_len 22 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 22 [] ∈ (kernelList.drop 20 |>.take 4) := by
    have : kernelList.getD 22 [] = (kernelList.drop 20 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c5 _ hmem
theorem kernel23_ok : reduceMat 1009 rowMatrix *ᵥ kernel23 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 23 []) (kernelList_row_len 23 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 23 [] ∈ (kernelList.drop 20 |>.take 4) := by
    have : kernelList.getD 23 [] = (kernelList.drop 20 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c5 _ hmem
theorem kernel24_ok : reduceMat 1009 rowMatrix *ᵥ kernel24 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 24 []) (kernelList_row_len 24 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 24 [] ∈ (kernelList.drop 24 |>.take 4) := by
    have : kernelList.getD 24 [] = (kernelList.drop 24 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c6 _ hmem
theorem kernel25_ok : reduceMat 1009 rowMatrix *ᵥ kernel25 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 25 []) (kernelList_row_len 25 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 25 [] ∈ (kernelList.drop 24 |>.take 4) := by
    have : kernelList.getD 25 [] = (kernelList.drop 24 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c6 _ hmem
theorem kernel26_ok : reduceMat 1009 rowMatrix *ᵥ kernel26 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 26 []) (kernelList_row_len 26 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 26 [] ∈ (kernelList.drop 24 |>.take 4) := by
    have : kernelList.getD 26 [] = (kernelList.drop 24 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c6 _ hmem
theorem kernel27_ok : reduceMat 1009 rowMatrix *ᵥ kernel27 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 27 []) (kernelList_row_len 27 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 27 [] ∈ (kernelList.drop 24 |>.take 4) := by
    have : kernelList.getD 27 [] = (kernelList.drop 24 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c6 _ hmem
theorem kernel28_ok : reduceMat 1009 rowMatrix *ᵥ kernel28 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 28 []) (kernelList_row_len 28 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 28 [] ∈ (kernelList.drop 28 |>.take 4) := by
    have : kernelList.getD 28 [] = (kernelList.drop 28 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c7 _ hmem
theorem kernel29_ok : reduceMat 1009 rowMatrix *ᵥ kernel29 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 29 []) (kernelList_row_len 29 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 29 [] ∈ (kernelList.drop 28 |>.take 4) := by
    have : kernelList.getD 29 [] = (kernelList.drop 28 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c7 _ hmem
theorem kernel30_ok : reduceMat 1009 rowMatrix *ᵥ kernel30 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 30 []) (kernelList_row_len 30 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 30 [] ∈ (kernelList.drop 28 |>.take 4) := by
    have : kernelList.getD 30 [] = (kernelList.drop 28 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c7 _ hmem
theorem kernel31_ok : reduceMat 1009 rowMatrix *ᵥ kernel31 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 31 []) (kernelList_row_len 31 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 31 [] ∈ (kernelList.drop 28 |>.take 4) := by
    have : kernelList.getD 31 [] = (kernelList.drop 28 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c7 _ hmem
theorem kernel32_ok : reduceMat 1009 rowMatrix *ᵥ kernel32 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 32 []) (kernelList_row_len 32 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 32 [] ∈ (kernelList.drop 32 |>.take 4) := by
    have : kernelList.getD 32 [] = (kernelList.drop 32 |>.take 4).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c8 _ hmem
theorem kernel33_ok : reduceMat 1009 rowMatrix *ᵥ kernel33 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 33 []) (kernelList_row_len 33 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 33 [] ∈ (kernelList.drop 32 |>.take 4) := by
    have : kernelList.getD 33 [] = (kernelList.drop 32 |>.take 4).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c8 _ hmem
theorem kernel34_ok : reduceMat 1009 rowMatrix *ᵥ kernel34 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 34 []) (kernelList_row_len 34 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 34 [] ∈ (kernelList.drop 32 |>.take 4) := by
    have : kernelList.getD 34 [] = (kernelList.drop 32 |>.take 4).getD 2 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c8 _ hmem
theorem kernel35_ok : reduceMat 1009 rowMatrix *ᵥ kernel35 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 35 []) (kernelList_row_len 35 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 35 [] ∈ (kernelList.drop 32 |>.take 4) := by
    have : kernelList.getD 35 [] = (kernelList.drop 32 |>.take 4).getD 3 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c8 _ hmem
theorem kernel36_ok : reduceMat 1009 rowMatrix *ᵥ kernel36 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 36 []) (kernelList_row_len 36 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 36 [] ∈ (kernelList.drop 36 |>.take 2) := by
    have : kernelList.getD 36 [] = (kernelList.drop 36 |>.take 2).getD 0 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c9 _ hmem
theorem kernel37_ok : reduceMat 1009 rowMatrix *ᵥ kernel37 = 0 := by
  apply kernel_of_checkKernelVec rowMatrix rowScaleVec scaledRows scaledRows_row_len scaledRows_sound (kernelList.getD 37 []) (kernelList_row_len 37 (by decide)) ?_ scaledRows_len
  have hmem : kernelList.getD 37 [] ∈ (kernelList.drop 36 |>.take 2) := by
    have : kernelList.getD 37 [] = (kernelList.drop 36 |>.take 2).getD 1 [] := by
      rw [List.getD_eq_getElem _ _ (by rw [kernelList_len]; decide), List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide), List.getElem_take, List.getElem_drop]
    rw [this, List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, kernelList_len]; decide)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp kernel_c9 _ hmem

def topNat : List Nat := [9, 17, 23, 27, 29, 38, 45, 50, 53, 54, 64, 72, 78, 82, 84, 93, 100, 105, 108, 109]
private theorem topCheck_ok : checkTopList 23 12 2 (18) colsList 0 topNat = true := by decide +kernel
private theorem topNat_nodup : topNat.Nodup := (checkTopList_sound 23 12 2 (18) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 110 := by
  have := (checkTopList_sound 23 12 2 (18) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 110) :
    columnWeight 23 12 2 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (18) ↔ j ∈ topNat := by
  have h := (checkTopList_sound 23 12 2 (18) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLe 23 12 2 (18) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBounds 12 (-32) (8) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 110) :=
  topIndices Finset.univ 23 12 2 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (18)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 110)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha

def system : MonomialSystem 23 12 2 1009 where
  n := 3
  N := 110
  R := 72
  free := 38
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
  hw := checkWeightLe_sound 23 12 2 (18) colsList colsList_len weightLe_ok
  budget := by decide
  lo := -32
  hi := 8
  exponent_bounds := checkExpBounds_sound 12 (-32) (8) colsList topNat expBounds_ok topColumns (by
    intro i; rw [top_ok, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hm; exact ⟨i.val, hm, rfl⟩)


def poly1 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 300, 0, 165, 0, 173, 0, 64, 0, 906, 0, 628, 0, 791, 0, 52, 0, 219, 0, 520]
def poly1Rev : List Nat := [520, 0, 219, 0, 52, 0, 791, 0, 628, 0, 906, 0, 64, 0, 173, 0, 165, 0, 300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem poly1_acc : topAccum 12 2 colsList (-32) (kernelList.getD 1 []) topNat (List.replicate 41 0) = poly1 := by decide +kernel
private theorem poly1_rev : poly1.reverse = poly1Rev := by decide +kernel
theorem value1_formula (a b : ZMod 1009) : system.value kernel1 a b = evalHomogFrom poly1 0 40 a b :=
  value_eq_evalHomog system colsList rfl topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) (kernelList.getD 1 []) poly1 poly1_acc a b

def poly21 : List Nat := [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 881, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 0, 888, 0, 999, 0, 800, 0, 575, 0, 348, 0, 500, 0, 817, 0, 455, 0, 201]
def poly21Rev : List Nat := [201, 0, 455, 0, 817, 0, 500, 0, 348, 0, 575, 0, 800, 0, 999, 0, 888, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 881, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
private theorem poly21_acc : topAccum 12 2 colsList (-32) (kernelList.getD 21 []) topNat (List.replicate 41 0) = poly21 := by decide +kernel
private theorem poly21_rev : poly21.reverse = poly21Rev := by decide +kernel
theorem value21_formula (a b : ZMod 1009) : system.value kernel21 a b = evalHomogFrom poly21 0 40 a b :=
  value_eq_evalHomog system colsList rfl topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) (kernelList.getD 21 []) poly21 poly21_acc a b

def poly0 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 366, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 235, 0, 322, 0, 831, 0, 586, 0, 611, 0, 992, 0, 143, 0, 469, 0, 591, 0, 75]
def poly0Rev : List Nat := [75, 0, 591, 0, 469, 0, 143, 0, 992, 0, 611, 0, 586, 0, 831, 0, 322, 0, 235, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 366, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem poly0_acc : topAccum 12 2 colsList (-32) (kernelList.getD 0 []) topNat (List.replicate 41 0) = poly0 := by decide +kernel
private theorem poly0_rev : poly0.reverse = poly0Rev := by decide +kernel
theorem value0_formula (a b : ZMod 1009) : system.value kernel0 a b = evalHomogFrom poly0 0 40 a b :=
  value_eq_evalHomog system colsList rfl topNat topNat_nodup topNat_lt top_ok (fun _ => ⟨rfl, rfl⟩) (kernelList.getD 0 []) poly0 poly0_acc a b

def coverPolysRev : List (List Nat) := [poly1Rev, poly21Rev]
private theorem group0 : groupCheck (anyPolyNonzero coverPolysRev) 0 = true := by decide +kernel
private theorem group1 : groupCheck (anyPolyNonzero coverPolysRev) 1 = true := by decide +kernel
private theorem group2 : groupCheck (anyPolyNonzero coverPolysRev) 2 = true := by decide +kernel
private theorem group3 : groupCheck (anyPolyNonzero coverPolysRev) 3 = true := by decide +kernel

theorem affine_nonzero (t : ZMod 1009) :
    ∃ p ∈ coverPolysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 :=
  exists_nonzero_of_groups coverPolysRev group0 group1 group2 group3 t

theorem infinity_nonzero : system.value kernel0 1 0 ≠ 0 := by
  rw [value0_formula, evalHomogFrom_one_zero poly0 0 40 (by decide) (by decide)]
  decide

theorem projective_covered : ∀ a b : ZMod 1009, a ≠ 0 ∨ b ≠ 0 →
    ∃ (sys : MonomialSystem 23 12 2 1009) (z : Fin sys.N → ZMod 1009),
      reduceMat 1009 sys.U *ᵥ z = 0 ∧ sys.value z a b ≠ 0 := by
  apply coverage_from_representatives
  · intro t
    obtain ⟨p, hp, hne⟩ := affine_nonzero t
    simp only [coverPolysRev, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← poly1_rev] at hne
      refine ⟨system, kernel1, kernel1_ok, ?_⟩
      rw [value1_formula, show 40 = poly1.length - 1 by decide]
      rwa [← evalHornerRev_sound poly1 t]
    · rw [← poly21_rev] at hne
      refine ⟨system, kernel21, kernel21_ok, ?_⟩
      rw [value21_formula, show 40 = poly21.length - 1 by decide]
      rwa [← evalHornerRev_sound poly21 t]
  · exact ⟨system, kernel0, kernel0_ok, infinity_nonzero⟩

theorem no_centered {K : Type*}
    [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hFP : F.poles = ∅) (hGP : G.poles = ∅)
    (hj : (exceptional (centeredLabels 23) (centeredLabels 12) F G).card ≤ 1)
    (hD : G.M = 2 * F.M) : False :=
  no_centered_of_projective_exclusion 23 12 2 1009 F G hFP hGP hj (by decide) hD
    (by decide) projective_covered

end
end Conjectures.Erdos.P931.IntegerK23L12D2

#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.pivot_nonzero_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.top_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel0_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel1_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel2_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel3_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel4_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel5_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel6_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel7_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel8_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel9_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel10_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel11_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel12_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel13_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel14_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel15_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel16_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel17_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel18_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel19_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel20_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel21_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel22_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel23_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel24_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel25_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel26_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel27_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel28_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel29_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel30_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel31_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel32_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel33_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel34_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel35_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel36_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.kernel37_ok
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.value1_formula
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.value21_formula
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.value0_formula
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.affine_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.infinity_nonzero
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.projective_covered
#print axioms Conjectures.Erdos.P931.IntegerK23L12D2.no_centered
