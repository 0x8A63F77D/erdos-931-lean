module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsList : List (Col 4) :=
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
  ⟨22,0,0,by decide⟩,
  ⟨24,0,0,by decide⟩,
  ⟨26,0,0,by decide⟩,
  ⟨28,0,0,by decide⟩,
  ⟨30,0,0,by decide⟩,
  ⟨32,0,0,by decide⟩,
  ⟨34,0,0,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨2,2,0,by decide⟩,
  ⟨4,2,0,by decide⟩,
  ⟨6,2,0,by decide⟩,
  ⟨8,2,0,by decide⟩,
  ⟨10,2,0,by decide⟩,
  ⟨12,2,0,by decide⟩,
  ⟨14,2,0,by decide⟩,
  ⟨16,2,0,by decide⟩,
  ⟨18,2,0,by decide⟩,
  ⟨20,2,0,by decide⟩,
  ⟨0,4,0,by decide⟩,
  ⟨2,4,0,by decide⟩,
  ⟨4,4,0,by decide⟩,
  ⟨6,4,0,by decide⟩,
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
  ⟨25,1,1,by decide⟩,
  ⟨27,1,1,by decide⟩,
  ⟨1,3,1,by decide⟩,
  ⟨3,3,1,by decide⟩,
  ⟨5,3,1,by decide⟩,
  ⟨7,3,1,by decide⟩,
  ⟨9,3,1,by decide⟩,
  ⟨11,3,1,by decide⟩,
  ⟨13,3,1,by decide⟩,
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
  ⟨20,0,2,by decide⟩,
  ⟨22,0,2,by decide⟩,
  ⟨24,0,2,by decide⟩,
  ⟨26,0,2,by decide⟩,
  ⟨28,0,2,by decide⟩,
  ⟨30,0,2,by decide⟩,
  ⟨32,0,2,by decide⟩,
  ⟨34,0,2,by decide⟩,
  ⟨0,2,2,by decide⟩,
  ⟨2,2,2,by decide⟩,
  ⟨4,2,2,by decide⟩,
  ⟨6,2,2,by decide⟩,
  ⟨8,2,2,by decide⟩,
  ⟨10,2,2,by decide⟩,
  ⟨12,2,2,by decide⟩,
  ⟨14,2,2,by decide⟩,
  ⟨16,2,2,by decide⟩,
  ⟨18,2,2,by decide⟩,
  ⟨20,2,2,by decide⟩,
  ⟨0,4,2,by decide⟩,
  ⟨2,4,2,by decide⟩,
  ⟨4,4,2,by decide⟩,
  ⟨6,4,2,by decide⟩,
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
  ⟨25,1,3,by decide⟩,
  ⟨27,1,3,by decide⟩,
  ⟨1,3,3,by decide⟩,
  ⟨3,3,3,by decide⟩,
  ⟨5,3,3,by decide⟩,
  ⟨7,3,3,by decide⟩,
  ⟨9,3,3,by decide⟩,
  ⟨11,3,3,by decide⟩,
  ⟨13,3,3,by decide⟩,
  ⟨0,0,4,by decide⟩,
  ⟨2,0,4,by decide⟩,
  ⟨4,0,4,by decide⟩,
  ⟨6,0,4,by decide⟩,
  ⟨8,0,4,by decide⟩,
  ⟨10,0,4,by decide⟩,
  ⟨12,0,4,by decide⟩,
  ⟨14,0,4,by decide⟩,
  ⟨16,0,4,by decide⟩,
  ⟨18,0,4,by decide⟩,
  ⟨20,0,4,by decide⟩,
  ⟨22,0,4,by decide⟩,
  ⟨24,0,4,by decide⟩,
  ⟨26,0,4,by decide⟩,
  ⟨28,0,4,by decide⟩,
  ⟨30,0,4,by decide⟩,
  ⟨32,0,4,by decide⟩,
  ⟨34,0,4,by decide⟩,
  ⟨0,2,4,by decide⟩,
  ⟨2,2,4,by decide⟩,
  ⟨4,2,4,by decide⟩,
  ⟨6,2,4,by decide⟩,
  ⟨8,2,4,by decide⟩,
  ⟨10,2,4,by decide⟩,
  ⟨12,2,4,by decide⟩,
  ⟨14,2,4,by decide⟩,
  ⟨16,2,4,by decide⟩,
  ⟨18,2,4,by decide⟩,
  ⟨20,2,4,by decide⟩,
  ⟨0,4,4,by decide⟩,
  ⟨2,4,4,by decide⟩,
  ⟨4,4,4,by decide⟩,
  ⟨6,4,4,by decide⟩
]
theorem colsList_len : colsList.length = 141 := by decide +kernel
def cols (i : Fin 141) : Col 4 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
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
  ⟨18,3,1,0,0,1,1⟩,
  ⟨19,2,0,0,0,1,1⟩,
  ⟨19,2,0,0,1,1,1⟩,
  ⟨19,2,0,0,0,1,2⟩,
  ⟨19,2,0,0,0,2,1⟩,
  ⟨19,2,0,1,0,1,1⟩,
  ⟨19,3,0,0,0,1,1⟩,
  ⟨19,3,0,0,1,1,1⟩,
  ⟨19,3,0,0,0,1,2⟩,
  ⟨19,3,0,0,0,2,1⟩,
  ⟨19,3,0,1,0,1,1⟩,
  ⟨19,2,1,0,0,1,1⟩,
  ⟨19,3,1,0,0,1,1⟩,
  ⟨20,2,0,0,0,1,1⟩,
  ⟨20,2,0,0,1,1,1⟩,
  ⟨20,2,0,0,0,1,2⟩,
  ⟨20,2,0,0,0,2,1⟩,
  ⟨20,2,0,1,0,1,1⟩,
  ⟨20,3,0,0,0,1,1⟩,
  ⟨20,3,0,0,1,1,1⟩,
  ⟨20,3,0,0,0,1,2⟩,
  ⟨20,3,0,0,0,2,1⟩,
  ⟨20,3,0,1,0,1,1⟩,
  ⟨20,2,1,0,0,1,1⟩,
  ⟨20,3,1,0,0,1,1⟩,
  ⟨21,2,0,0,0,1,1⟩,
  ⟨21,2,0,0,1,1,1⟩,
  ⟨21,2,0,0,0,1,2⟩,
  ⟨21,2,0,0,0,2,1⟩,
  ⟨21,2,0,1,0,1,1⟩,
  ⟨21,3,0,0,0,1,1⟩,
  ⟨21,3,0,0,1,1,1⟩,
  ⟨21,3,0,0,0,1,2⟩,
  ⟨21,3,0,0,0,2,1⟩,
  ⟨21,3,0,1,0,1,1⟩,
  ⟨21,2,1,0,0,1,1⟩,
  ⟨21,3,1,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 132 := by decide +kernel
def repSpec (r : Fin 132) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 132) (Fin 141) ℤ :=
  fun r j => specEntry 22 4 4 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 22 then i else 22 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 4 then j else 4 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 0, 5, 9, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 16, 22, 0, 17, 21, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 28, 34, 0, 29, 33, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 40, 46, 0, 41, 45, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 52, 58, 0, 53, 57, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 64, 70, 0, 65, 69, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 76, 82, 0, 77, 81, 83, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 88, 94, 0, 89, 93, 95, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 100, 106, 0, 101, 105, 107, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 112, 118, 0, 113, 117, 119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 124, 130, 0, 125, 129, 131, 0]
def jetTable : List Nat := [0, 1, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 2 && y == 1 then 2 else 3

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 4 + a.j) * 2 + a.r) * 2 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 132 :=
  ⟨(collapsedBaseTable.getD (((ri * 4 + rj) * 2 + r) * 2 + dd) 0 - 1 + h) % 132, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 132 :=
  let base := groupBaseTable.getD (((a.i * 4 + a.j) * 2 + a.r) * 2 + a.d) 0
  let off := jetTable.getD (((a.r * 2 + a.d) * 3 + pairIdx a.x a.y) * 4 + a.t) 0
  ⟨(base + off) % 132, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 132 × ℚ) :=
  specComb 22 4 4 0 0 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 22 4 0 0 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 22 4 4 1 1 0 0 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 22 4 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 22 4 1 1 0 0 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 22 ∧ rs.j < 4 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 132) : ZMod 1009 := rowScaleSpec 22 4 4 (repSpec r)
theorem rowScaleVec_ne (r : Fin 132) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 132) (j : Fin 141) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 4
        (intMod1009 (labelZ 22 (repSpec r).i)) (intMod1009 (labelZ 4 (repSpec r).j))
        (tagModNat 22 (repSpec r).i) (tagModNat 4 (repSpec r).j)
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

def pivL : List Nat := [18, 29, 0, 19, 30, 20, 31, 21, 32, 22, 23, 24, 25, 26, 27, 28, 42, 35, 47, 39, 106, 38, 50, 54, 108, 36, 104, 37, 80, 86, 4, 6, 10, 8, 17, 12, 16, 14, 13, 3, 2, 9, 15, 1, 7, 5, 11, 56, 96, 134, 72, 90, 89, 43, 60, 88, 92, 99, 85, 73, 101, 76, 40, 74, 116, 75, 91, 84, 87, 48, 59, 61, 136, 70, 79, 65, 128, 58, 105, 55, 46, 113, 115, 98, 93, 114, 49, 62, 78, 100, 45, 94, 118, 67, 109, 133, 130, 97, 135, 57, 52, 63, 102, 34, 44, 110, 51, 95, 103, 66, 33, 64, 68, 71, 69, 41, 83, 117, 112, 119, 120, 111, 127, 81, 129, 77, 131, 132, 107, 53, 126, 82]
theorem pivL_len : pivL.length = 132 := by decide +kernel
def freeL : List Nat := [121, 122, 123, 124, 125, 137, 138, 139, 140]
def invPivL : List Nat := [2, 43, 40, 39, 30, 45, 31, 44, 33, 41, 32, 46, 35, 38, 37, 42, 36, 34, 0, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 1, 4, 6, 8, 110, 103, 17, 25, 27, 21, 19, 62, 115, 16, 53, 104, 90, 80, 18, 69, 86, 22, 106, 100, 129, 23, 79, 47, 99, 77, 70, 54, 71, 87, 101, 111, 75, 109, 93, 112, 114, 73, 113, 50, 59, 63, 65, 61, 125, 88, 74, 28, 123, 131, 116, 67, 58, 29, 68, 55, 52, 51, 66, 56, 84, 91, 107, 48, 97, 83, 57, 89, 60, 102, 108, 26, 78, 20, 128, 24, 94, 105, 121, 118, 81, 85, 82, 64, 117, 92, 119, 120, 132, 133, 134, 135, 136, 130, 122, 76, 124, 96, 126, 127, 95, 49, 98, 72, 137, 138, 139, 140]
theorem pivotMap_ok : checkPivotMap 141 132 9 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 132 ⊕ Fin 9 ≃ Fin 141 := pivotEquivOfLists 141 132 9 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [4, 9, 2, 16, 21, 88, 93, 28, 33, 52, 64, 40, 124, 76, 112, 100, 57, 69, 45, 81, 105, 117, 129, 7, 8, 1, 0, 3, 5, 6, 41, 47, 55, 32, 63, 119, 70, 80, 101, 19, 11, 58, 94, 82, 122, 111, 35, 25, 31, 24, 27, 30, 29, 26, 126, 121, 120, 123, 125, 127, 128, 13, 62, 72, 17, 67, 66, 87, 74, 34, 37, 86, 85, 73, 95, 75, 116, 84, 10, 91, 113, 115, 77, 79, 43, 78, 46, 23, 15, 89, 90, 83, 38, 48, 42, 44, 96, 97, 98, 99, 65, 92, 102, 103, 104, 114, 106, 107, 108, 109, 110, 53, 118, 71, 59, 130, 61, 18, 14, 51, 22, 131, 68, 50, 12, 36, 54, 20, 60, 56, 39, 49]
def invRpermL : List Nat := [26, 25, 2, 27, 0, 28, 29, 23, 24, 1, 78, 40, 124, 61, 118, 88, 3, 64, 117, 39, 127, 4, 120, 87, 49, 47, 53, 50, 7, 52, 51, 48, 33, 8, 69, 46, 125, 70, 92, 130, 11, 30, 94, 84, 95, 18, 86, 31, 93, 131, 123, 119, 9, 111, 126, 32, 129, 16, 41, 114, 128, 116, 62, 34, 10, 100, 66, 65, 122, 17, 36, 113, 63, 73, 68, 75, 13, 82, 85, 83, 37, 19, 43, 91, 77, 72, 71, 67, 5, 89, 90, 79, 101, 6, 42, 74, 96, 97, 98, 99, 15, 38, 102, 103, 104, 20, 106, 107, 108, 109, 110, 45, 14, 80, 105, 81, 76, 21, 112, 35, 56, 55, 44, 57, 12, 58, 54, 59, 60, 22, 115, 121]
theorem rpermMap_ok : checkPermMap 132 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 132) := permOfLists 132 rpermL invRpermL rpermMap_ok



def topNat : List Nat := [17, 28, 32, 46, 53, 71, 82, 86, 100, 107, 125, 136, 140]
private theorem topCheck_ok : checkTopListN 22 4 7 (34) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 22 4 7 (34) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 141 := by
  have := (checkTopListN_sound 22 4 7 (34) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 141) :
    columnWeight 22 4 7 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (34) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 22 4 7 (34) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 22 4 7 (34) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 4 (-12) (4) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 141) :=
  topIndices Finset.univ 22 4 7 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (34)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 141)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha





end
end Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K

#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK22L4D7.Sys0_K.top_ok
