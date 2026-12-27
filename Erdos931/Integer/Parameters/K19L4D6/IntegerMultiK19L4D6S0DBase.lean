module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D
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
  ⟨11,0,0,by decide⟩,
  ⟨13,0,0,by decide⟩,
  ⟨15,0,0,by decide⟩,
  ⟨17,0,0,by decide⟩,
  ⟨19,0,0,by decide⟩,
  ⟨21,0,0,by decide⟩,
  ⟨23,0,0,by decide⟩,
  ⟨25,0,0,by decide⟩,
  ⟨27,0,0,by decide⟩,
  ⟨29,0,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨3,2,0,by decide⟩,
  ⟨5,2,0,by decide⟩,
  ⟨7,2,0,by decide⟩,
  ⟨9,2,0,by decide⟩,
  ⟨11,2,0,by decide⟩,
  ⟨13,2,0,by decide⟩,
  ⟨15,2,0,by decide⟩,
  ⟨17,2,0,by decide⟩,
  ⟨1,4,0,by decide⟩,
  ⟨3,4,0,by decide⟩,
  ⟨5,4,0,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨3,1,1,by decide⟩,
  ⟨5,1,1,by decide⟩,
  ⟨7,1,1,by decide⟩,
  ⟨9,1,1,by decide⟩,
  ⟨11,1,1,by decide⟩,
  ⟨13,1,1,by decide⟩,
  ⟨15,1,1,by decide⟩,
  ⟨17,1,1,by decide⟩,
  ⟨19,1,1,by decide⟩,
  ⟨21,1,1,by decide⟩,
  ⟨23,1,1,by decide⟩,
  ⟨1,3,1,by decide⟩,
  ⟨3,3,1,by decide⟩,
  ⟨5,3,1,by decide⟩,
  ⟨7,3,1,by decide⟩,
  ⟨9,3,1,by decide⟩,
  ⟨11,3,1,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨5,0,2,by decide⟩,
  ⟨7,0,2,by decide⟩,
  ⟨9,0,2,by decide⟩,
  ⟨11,0,2,by decide⟩,
  ⟨13,0,2,by decide⟩,
  ⟨15,0,2,by decide⟩,
  ⟨17,0,2,by decide⟩,
  ⟨19,0,2,by decide⟩,
  ⟨21,0,2,by decide⟩,
  ⟨23,0,2,by decide⟩,
  ⟨25,0,2,by decide⟩,
  ⟨27,0,2,by decide⟩,
  ⟨29,0,2,by decide⟩,
  ⟨1,2,2,by decide⟩,
  ⟨3,2,2,by decide⟩,
  ⟨5,2,2,by decide⟩,
  ⟨7,2,2,by decide⟩,
  ⟨9,2,2,by decide⟩,
  ⟨11,2,2,by decide⟩,
  ⟨13,2,2,by decide⟩,
  ⟨15,2,2,by decide⟩,
  ⟨17,2,2,by decide⟩,
  ⟨1,4,2,by decide⟩,
  ⟨3,4,2,by decide⟩,
  ⟨5,4,2,by decide⟩,
  ⟨1,1,3,by decide⟩,
  ⟨3,1,3,by decide⟩,
  ⟨5,1,3,by decide⟩,
  ⟨7,1,3,by decide⟩,
  ⟨9,1,3,by decide⟩,
  ⟨11,1,3,by decide⟩,
  ⟨13,1,3,by decide⟩,
  ⟨15,1,3,by decide⟩,
  ⟨17,1,3,by decide⟩,
  ⟨19,1,3,by decide⟩,
  ⟨21,1,3,by decide⟩,
  ⟨23,1,3,by decide⟩,
  ⟨1,3,3,by decide⟩,
  ⟨3,3,3,by decide⟩,
  ⟨5,3,3,by decide⟩,
  ⟨7,3,3,by decide⟩,
  ⟨9,3,3,by decide⟩,
  ⟨11,3,3,by decide⟩,
  ⟨1,0,4,by decide⟩,
  ⟨3,0,4,by decide⟩,
  ⟨5,0,4,by decide⟩,
  ⟨7,0,4,by decide⟩,
  ⟨9,0,4,by decide⟩,
  ⟨11,0,4,by decide⟩,
  ⟨13,0,4,by decide⟩,
  ⟨15,0,4,by decide⟩,
  ⟨17,0,4,by decide⟩,
  ⟨19,0,4,by decide⟩,
  ⟨21,0,4,by decide⟩,
  ⟨23,0,4,by decide⟩,
  ⟨25,0,4,by decide⟩,
  ⟨27,0,4,by decide⟩,
  ⟨29,0,4,by decide⟩,
  ⟨1,2,4,by decide⟩,
  ⟨3,2,4,by decide⟩,
  ⟨5,2,4,by decide⟩,
  ⟨7,2,4,by decide⟩,
  ⟨9,2,4,by decide⟩,
  ⟨11,2,4,by decide⟩,
  ⟨13,2,4,by decide⟩,
  ⟨15,2,4,by decide⟩,
  ⟨17,2,4,by decide⟩,
  ⟨1,4,4,by decide⟩,
  ⟨3,4,4,by decide⟩,
  ⟨5,4,4,by decide⟩
]
theorem colsList_len : colsList.length = 117 := by decide +kernel
def cols (i : Fin 117) : Col 4 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨9,2,1,0,0,1,1⟩,
  ⟨9,3,1,0,0,1,1⟩,
  ⟨10,2,0,0,0,1,1⟩,
  ⟨10,2,0,0,1,1,1⟩,
  ⟨10,2,0,0,0,1,2⟩,
  ⟨10,2,0,0,0,2,1⟩,
  ⟨10,2,0,1,0,1,1⟩,
  ⟨10,3,0,0,0,1,1⟩,
  ⟨10,3,0,0,1,1,1⟩,
  ⟨10,3,0,0,0,1,2⟩,
  ⟨10,3,0,0,0,2,1⟩,
  ⟨10,3,0,1,0,1,1⟩,
  ⟨10,2,1,0,0,1,1⟩,
  ⟨10,3,1,0,0,1,1⟩,
  ⟨11,2,0,0,0,1,1⟩,
  ⟨11,2,0,0,1,1,1⟩,
  ⟨11,2,0,0,0,1,2⟩,
  ⟨11,2,0,0,0,2,1⟩,
  ⟨11,2,0,1,0,1,1⟩,
  ⟨11,3,0,0,0,1,1⟩,
  ⟨11,3,0,0,1,1,1⟩,
  ⟨11,3,0,0,0,1,2⟩,
  ⟨11,3,0,0,0,2,1⟩,
  ⟨11,3,0,1,0,1,1⟩,
  ⟨11,2,1,0,0,1,1⟩,
  ⟨11,3,1,0,0,1,1⟩,
  ⟨12,2,0,0,0,1,1⟩,
  ⟨12,2,0,0,1,1,1⟩,
  ⟨12,2,0,0,0,1,2⟩,
  ⟨12,2,0,0,0,2,1⟩,
  ⟨12,2,0,1,0,1,1⟩,
  ⟨12,3,0,0,0,1,1⟩,
  ⟨12,3,0,0,1,1,1⟩,
  ⟨12,3,0,0,0,1,2⟩,
  ⟨12,3,0,0,0,2,1⟩,
  ⟨12,3,0,1,0,1,1⟩,
  ⟨12,2,1,0,0,1,1⟩,
  ⟨12,3,1,0,0,1,1⟩,
  ⟨13,2,0,0,0,1,1⟩,
  ⟨13,2,0,0,1,1,1⟩,
  ⟨13,2,0,0,0,1,2⟩,
  ⟨13,2,0,0,0,2,1⟩,
  ⟨13,2,0,1,0,1,1⟩,
  ⟨13,3,0,0,0,1,1⟩,
  ⟨13,3,0,0,1,1,1⟩,
  ⟨13,3,0,0,0,1,2⟩,
  ⟨13,3,0,0,0,2,1⟩,
  ⟨13,3,0,1,0,1,1⟩,
  ⟨13,2,1,0,0,1,1⟩,
  ⟨13,3,1,0,0,1,1⟩,
  ⟨14,2,0,0,0,1,1⟩,
  ⟨14,2,0,0,1,1,1⟩,
  ⟨14,2,0,0,0,1,2⟩,
  ⟨14,2,0,0,0,2,1⟩,
  ⟨14,2,0,1,0,1,1⟩,
  ⟨14,3,0,0,0,1,1⟩,
  ⟨14,3,0,0,1,1,1⟩,
  ⟨14,3,0,0,0,1,2⟩,
  ⟨14,3,0,0,0,2,1⟩,
  ⟨14,3,0,1,0,1,1⟩,
  ⟨14,2,1,0,0,1,1⟩,
  ⟨14,3,1,0,0,1,1⟩,
  ⟨15,2,0,0,0,1,1⟩,
  ⟨15,2,0,0,1,1,1⟩,
  ⟨15,2,0,0,0,1,2⟩,
  ⟨15,2,0,0,0,2,1⟩,
  ⟨15,2,0,1,0,1,1⟩,
  ⟨15,3,0,0,0,1,1⟩,
  ⟨15,3,0,0,1,1,1⟩,
  ⟨15,3,0,0,0,1,2⟩,
  ⟨15,3,0,0,0,2,1⟩,
  ⟨15,3,0,1,0,1,1⟩,
  ⟨15,2,1,0,0,1,1⟩,
  ⟨15,3,1,0,0,1,1⟩,
  ⟨16,2,0,0,0,1,1⟩,
  ⟨16,2,0,0,1,1,1⟩,
  ⟨16,2,0,0,0,1,2⟩,
  ⟨16,2,0,0,0,2,1⟩,
  ⟨16,2,0,1,0,1,1⟩,
  ⟨16,3,0,0,0,1,1⟩,
  ⟨16,3,0,0,1,1,1⟩,
  ⟨16,3,0,0,0,1,2⟩,
  ⟨16,3,0,0,0,2,1⟩,
  ⟨16,3,0,1,0,1,1⟩,
  ⟨16,2,1,0,0,1,1⟩,
  ⟨16,3,1,0,0,1,1⟩,
  ⟨17,2,0,0,0,1,1⟩,
  ⟨17,2,0,0,1,1,1⟩,
  ⟨17,2,0,0,0,1,2⟩,
  ⟨17,2,0,0,0,2,1⟩,
  ⟨17,2,0,1,0,1,1⟩,
  ⟨17,3,0,0,0,1,1⟩,
  ⟨17,3,0,0,1,1,1⟩,
  ⟨17,3,0,0,0,1,2⟩,
  ⟨17,3,0,0,0,2,1⟩,
  ⟨17,3,0,1,0,1,1⟩,
  ⟨17,2,1,0,0,1,1⟩,
  ⟨17,3,1,0,0,1,1⟩,
  ⟨18,2,0,0,0,1,1⟩,
  ⟨18,2,0,0,1,1,1⟩,
  ⟨18,2,0,0,0,1,2⟩,
  ⟨18,2,0,0,0,2,1⟩,
  ⟨18,2,0,1,0,1,1⟩,
  ⟨18,3,0,0,0,1,1⟩,
  ⟨18,3,0,0,1,1,1⟩,
  ⟨18,3,0,0,0,1,2⟩,
  ⟨18,3,0,0,0,2,1⟩,
  ⟨18,3,0,1,0,1,1⟩,
  ⟨18,2,1,0,0,1,1⟩,
  ⟨18,3,1,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 110 := by decide +kernel
def repSpec (r : Fin 110) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 110) (Fin 117) ℤ :=
  fun r j => specEntry 19 4 4 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 19 then i else 19 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 12, 0, 7, 11, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 18, 24, 0, 19, 23, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 30, 36, 0, 31, 35, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 42, 48, 0, 43, 47, 49, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 54, 60, 0, 55, 59, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 66, 72, 0, 67, 71, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 78, 84, 0, 79, 83, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 90, 96, 0, 91, 95, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98, 102, 108, 0, 103, 107, 109, 0]
def jetTable : List Nat := [0, 1, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 2 && y == 1 then 2 else 3

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 2 + a.r) * 2 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 110 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 2 + r) * 2 + dd) 0 - 1 + h) % 110, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 110 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 2 + a.r) * 2 + a.d) 0
  let off := jetTable.getD (((a.r * 2 + a.d) * 3 + pairIdx a.x a.y) * 4 + a.t) 0
  ⟨(base + off) % 110, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 110 × ℚ) :=
  specComb 19 4 4 1 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 19 4 1 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 19 4 4 1 1 1 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 19 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 19 4 1 1 1 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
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

def rowScaleVec (r : Fin 110) : ZMod 1009 := rowScaleSpec 19 4 4 (repSpec r)
theorem rowScaleVec_ne (r : Fin 110) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 110) (j : Fin 117) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 4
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

def pivL : List Nat := [0, 15, 24, 16, 17, 25, 18, 19, 20, 21, 22, 23, 26, 33, 88, 30, 113, 28, 35, 43, 8, 9, 10, 11, 2, 5, 7, 4, 1, 13, 6, 12, 14, 3, 69, 42, 51, 99, 58, 31, 40, 100, 55, 97, 65, 67, 83, 70, 27, 49, 38, 44, 60, 62, 63, 77, 50, 78, 84, 64, 34, 98, 52, 82, 72, 39, 110, 45, 68, 107, 76, 37, 95, 73, 74, 92, 94, 112, 57, 75, 91, 56, 86, 81, 105, 54, 85, 89, 32, 87, 90, 80, 59, 93, 47, 61, 71, 41, 106, 96, 36, 46, 79, 53, 48, 29, 66, 111, 108, 109]
theorem pivL_len : pivL.length = 110 := by decide +kernel
def freeL : List Nat := [101, 102, 103, 104, 114, 115, 116]
def invPivL : List Nat := [0, 28, 24, 33, 27, 25, 30, 26, 20, 21, 22, 23, 31, 29, 32, 1, 3, 4, 6, 7, 8, 9, 10, 11, 2, 5, 12, 48, 17, 105, 15, 39, 88, 13, 60, 18, 100, 71, 50, 65, 40, 97, 35, 19, 51, 67, 101, 94, 104, 49, 56, 36, 62, 103, 85, 42, 81, 78, 38, 92, 52, 95, 53, 54, 59, 44, 106, 45, 68, 34, 47, 96, 64, 73, 74, 79, 70, 55, 57, 102, 91, 83, 63, 46, 58, 86, 82, 89, 14, 87, 90, 80, 75, 93, 76, 72, 99, 43, 61, 37, 41, 110, 111, 112, 113, 84, 98, 69, 108, 109, 66, 107, 77, 16, 114, 115, 116]
theorem pivotMap_ok : checkPivotMap 117 110 7 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 110 ⊕ Fin 7 ≃ Fin 117 := pivotEquivOfLists 117 110 7 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 1, 6, 11, 18, 23, 42, 107, 30, 54, 66, 78, 35, 47, 59, 71, 83, 102, 90, 95, 26, 36, 41, 4, 25, 58, 70, 21, 60, 48, 91, 108, 77, 12, 46, 2, 43, 74, 33, 38, 89, 22, 39, 62, 13, 69, 49, 68, 51, 86, 64, 37, 52, 56, 40, 53, 57, 24, 55, 61, 3, 81, 20, 63, 80, 50, 10, 67, 44, 45, 65, 15, 16, 73, 29, 75, 76, 32, 28, 79, 27, 14, 82, 72, 84, 85, 34, 92, 88, 9, 5, 8, 87, 93, 94, 19, 17, 7, 31, 99, 100, 101, 96, 103, 97, 109, 106, 104, 98, 105]
def invRpermL : List Nat := [0, 1, 35, 60, 23, 90, 2, 97, 91, 89, 66, 3, 33, 44, 81, 71, 72, 96, 4, 95, 62, 27, 41, 5, 57, 24, 20, 80, 78, 74, 8, 98, 77, 38, 86, 12, 21, 51, 39, 42, 54, 22, 6, 36, 68, 69, 34, 13, 29, 46, 65, 48, 52, 55, 9, 58, 53, 56, 25, 14, 28, 59, 43, 63, 50, 70, 10, 67, 47, 45, 26, 15, 83, 73, 37, 75, 76, 32, 11, 79, 64, 61, 82, 16, 84, 85, 49, 92, 88, 40, 18, 30, 87, 93, 94, 19, 102, 104, 108, 99, 100, 101, 17, 103, 107, 109, 106, 7, 31, 105]
theorem rpermMap_ok : checkPermMap 110 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 110) := permOfLists 110 rpermL invRpermL rpermMap_ok



def topNat : List Nat := [14, 23, 26, 38, 44, 59, 68, 71, 83, 89, 104, 113, 116]
private theorem topCheck_ok : checkTopListN 19 4 6 (29) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 19 4 6 (29) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 117 := by
  have := (checkTopListN_sound 19 4 6 (29) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 117) :
    columnWeight 19 4 6 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (29) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 19 4 6 (29) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 19 4 6 (29) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-12) (4) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 117) :=
  topIndices Finset.univ 19 4 6 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (29)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 117)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha





end
end Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D

#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK19L4D6.Sys0_D.top_ok
