module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsList : List (Col 5) :=
  [
  ⟨1,1,0,by decide⟩,
  ⟨3,1,0,by decide⟩,
  ⟨5,1,0,by decide⟩,
  ⟨7,1,0,by decide⟩,
  ⟨9,1,0,by decide⟩,
  ⟨11,1,0,by decide⟩,
  ⟨13,1,0,by decide⟩,
  ⟨15,1,0,by decide⟩,
  ⟨17,1,0,by decide⟩,
  ⟨19,1,0,by decide⟩,
  ⟨21,1,0,by decide⟩,
  ⟨23,1,0,by decide⟩,
  ⟨25,1,0,by decide⟩,
  ⟨27,1,0,by decide⟩,
  ⟨29,1,0,by decide⟩,
  ⟨31,1,0,by decide⟩,
  ⟨33,1,0,by decide⟩,
  ⟨35,1,0,by decide⟩,
  ⟨37,1,0,by decide⟩,
  ⟨39,1,0,by decide⟩,
  ⟨1,3,0,by decide⟩,
  ⟨3,3,0,by decide⟩,
  ⟨5,3,0,by decide⟩,
  ⟨7,3,0,by decide⟩,
  ⟨9,3,0,by decide⟩,
  ⟨11,3,0,by decide⟩,
  ⟨13,3,0,by decide⟩,
  ⟨15,3,0,by decide⟩,
  ⟨17,3,0,by decide⟩,
  ⟨19,3,0,by decide⟩,
  ⟨21,3,0,by decide⟩,
  ⟨23,3,0,by decide⟩,
  ⟨25,3,0,by decide⟩,
  ⟨1,5,0,by decide⟩,
  ⟨3,5,0,by decide⟩,
  ⟨5,5,0,by decide⟩,
  ⟨7,5,0,by decide⟩,
  ⟨9,5,0,by decide⟩,
  ⟨11,5,0,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨4,1,1,by decide⟩,
  ⟨6,1,1,by decide⟩,
  ⟨8,1,1,by decide⟩,
  ⟨10,1,1,by decide⟩,
  ⟨12,1,1,by decide⟩,
  ⟨14,1,1,by decide⟩,
  ⟨16,1,1,by decide⟩,
  ⟨18,1,1,by decide⟩,
  ⟨20,1,1,by decide⟩,
  ⟨22,1,1,by decide⟩,
  ⟨24,1,1,by decide⟩,
  ⟨26,1,1,by decide⟩,
  ⟨28,1,1,by decide⟩,
  ⟨30,1,1,by decide⟩,
  ⟨32,1,1,by decide⟩,
  ⟨34,1,1,by decide⟩,
  ⟨36,1,1,by decide⟩,
  ⟨0,3,1,by decide⟩,
  ⟨2,3,1,by decide⟩,
  ⟨4,3,1,by decide⟩,
  ⟨6,3,1,by decide⟩,
  ⟨8,3,1,by decide⟩,
  ⟨10,3,1,by decide⟩,
  ⟨12,3,1,by decide⟩,
  ⟨14,3,1,by decide⟩,
  ⟨16,3,1,by decide⟩,
  ⟨18,3,1,by decide⟩,
  ⟨20,3,1,by decide⟩,
  ⟨22,3,1,by decide⟩,
  ⟨0,5,1,by decide⟩,
  ⟨2,5,1,by decide⟩,
  ⟨4,5,1,by decide⟩,
  ⟨6,5,1,by decide⟩,
  ⟨8,5,1,by decide⟩,
  ⟨1,1,2,by decide⟩,
  ⟨3,1,2,by decide⟩,
  ⟨5,1,2,by decide⟩,
  ⟨7,1,2,by decide⟩,
  ⟨9,1,2,by decide⟩,
  ⟨11,1,2,by decide⟩,
  ⟨13,1,2,by decide⟩,
  ⟨15,1,2,by decide⟩,
  ⟨17,1,2,by decide⟩,
  ⟨19,1,2,by decide⟩,
  ⟨21,1,2,by decide⟩,
  ⟨23,1,2,by decide⟩,
  ⟨25,1,2,by decide⟩,
  ⟨27,1,2,by decide⟩,
  ⟨29,1,2,by decide⟩,
  ⟨31,1,2,by decide⟩,
  ⟨33,1,2,by decide⟩,
  ⟨1,3,2,by decide⟩,
  ⟨3,3,2,by decide⟩,
  ⟨5,3,2,by decide⟩,
  ⟨7,3,2,by decide⟩,
  ⟨9,3,2,by decide⟩,
  ⟨11,3,2,by decide⟩,
  ⟨13,3,2,by decide⟩,
  ⟨15,3,2,by decide⟩,
  ⟨17,3,2,by decide⟩,
  ⟨19,3,2,by decide⟩,
  ⟨1,5,2,by decide⟩,
  ⟨3,5,2,by decide⟩,
  ⟨5,5,2,by decide⟩,
  ⟨0,1,3,by decide⟩,
  ⟨2,1,3,by decide⟩,
  ⟨4,1,3,by decide⟩,
  ⟨6,1,3,by decide⟩,
  ⟨8,1,3,by decide⟩,
  ⟨10,1,3,by decide⟩,
  ⟨12,1,3,by decide⟩,
  ⟨14,1,3,by decide⟩,
  ⟨16,1,3,by decide⟩,
  ⟨18,1,3,by decide⟩,
  ⟨20,1,3,by decide⟩,
  ⟨22,1,3,by decide⟩,
  ⟨24,1,3,by decide⟩,
  ⟨26,1,3,by decide⟩,
  ⟨28,1,3,by decide⟩,
  ⟨30,1,3,by decide⟩,
  ⟨0,3,3,by decide⟩,
  ⟨2,3,3,by decide⟩,
  ⟨4,3,3,by decide⟩,
  ⟨6,3,3,by decide⟩,
  ⟨8,3,3,by decide⟩,
  ⟨10,3,3,by decide⟩,
  ⟨12,3,3,by decide⟩,
  ⟨14,3,3,by decide⟩,
  ⟨16,3,3,by decide⟩,
  ⟨0,5,3,by decide⟩,
  ⟨2,5,3,by decide⟩,
  ⟨1,1,4,by decide⟩,
  ⟨3,1,4,by decide⟩,
  ⟨5,1,4,by decide⟩,
  ⟨7,1,4,by decide⟩,
  ⟨9,1,4,by decide⟩,
  ⟨11,1,4,by decide⟩,
  ⟨13,1,4,by decide⟩,
  ⟨15,1,4,by decide⟩,
  ⟨17,1,4,by decide⟩,
  ⟨19,1,4,by decide⟩,
  ⟨21,1,4,by decide⟩,
  ⟨23,1,4,by decide⟩,
  ⟨25,1,4,by decide⟩,
  ⟨27,1,4,by decide⟩,
  ⟨1,3,4,by decide⟩,
  ⟨3,3,4,by decide⟩,
  ⟨5,3,4,by decide⟩,
  ⟨7,3,4,by decide⟩,
  ⟨9,3,4,by decide⟩,
  ⟨11,3,4,by decide⟩,
  ⟨13,3,4,by decide⟩,
  ⟨0,1,5,by decide⟩,
  ⟨2,1,5,by decide⟩,
  ⟨4,1,5,by decide⟩,
  ⟨6,1,5,by decide⟩,
  ⟨8,1,5,by decide⟩,
  ⟨10,1,5,by decide⟩,
  ⟨12,1,5,by decide⟩,
  ⟨14,1,5,by decide⟩,
  ⟨16,1,5,by decide⟩,
  ⟨18,1,5,by decide⟩,
  ⟨20,1,5,by decide⟩,
  ⟨22,1,5,by decide⟩,
  ⟨24,1,5,by decide⟩,
  ⟨0,3,5,by decide⟩,
  ⟨2,3,5,by decide⟩,
  ⟨4,3,5,by decide⟩,
  ⟨6,3,5,by decide⟩,
  ⟨8,3,5,by decide⟩,
  ⟨10,3,5,by decide⟩
]
theorem colsList_len : colsList.length = 172 := by decide +kernel
def cols (i : Fin 172) : Col 5 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨9,1,0,1,0,1,1⟩,
  ⟨9,1,0,1,1,1,1⟩,
  ⟨9,1,0,1,0,2,1⟩,
  ⟨9,2,0,0,0,0,0⟩,
  ⟨9,2,0,0,1,0,0⟩,
  ⟨9,2,0,0,2,0,0⟩,
  ⟨9,2,0,0,3,0,0⟩,
  ⟨9,2,0,0,4,0,0⟩,
  ⟨9,2,0,0,5,0,0⟩,
  ⟨9,2,0,1,0,1,1⟩,
  ⟨9,2,0,1,1,1,1⟩,
  ⟨9,2,0,1,0,2,1⟩,
  ⟨9,2,0,2,0,1,1⟩,
  ⟨9,1,1,1,0,1,1⟩,
  ⟨9,2,1,0,0,1,1⟩,
  ⟨9,2,1,0,1,1,1⟩,
  ⟨9,2,1,0,0,1,2⟩,
  ⟨9,2,1,1,0,1,1⟩,
  ⟨9,2,2,0,0,1,1⟩,
  ⟨10,1,0,1,0,1,1⟩,
  ⟨10,1,0,1,1,1,1⟩,
  ⟨10,1,0,1,0,2,1⟩,
  ⟨10,2,0,0,0,0,0⟩,
  ⟨10,2,0,0,1,0,0⟩,
  ⟨10,2,0,0,2,0,0⟩,
  ⟨10,2,0,0,3,0,0⟩,
  ⟨10,2,0,0,4,0,0⟩,
  ⟨10,2,0,0,5,0,0⟩,
  ⟨10,2,0,1,0,1,1⟩,
  ⟨10,2,0,1,1,1,1⟩,
  ⟨10,2,0,1,0,2,1⟩,
  ⟨10,2,0,2,0,1,1⟩,
  ⟨10,1,1,1,0,1,1⟩,
  ⟨10,2,1,0,0,1,1⟩,
  ⟨10,2,1,0,1,1,1⟩,
  ⟨10,2,1,0,0,1,2⟩,
  ⟨10,2,1,1,0,1,1⟩,
  ⟨10,2,2,0,0,1,1⟩,
  ⟨11,1,0,1,0,1,1⟩,
  ⟨11,1,0,1,1,1,1⟩,
  ⟨11,1,0,1,0,2,1⟩,
  ⟨11,2,0,0,0,0,0⟩,
  ⟨11,2,0,0,1,0,0⟩,
  ⟨11,2,0,0,2,0,0⟩,
  ⟨11,2,0,0,3,0,0⟩,
  ⟨11,2,0,0,4,0,0⟩,
  ⟨11,2,0,0,5,0,0⟩,
  ⟨11,2,0,1,0,1,1⟩,
  ⟨11,2,0,1,1,1,1⟩,
  ⟨11,2,0,1,0,2,1⟩,
  ⟨11,2,0,2,0,1,1⟩,
  ⟨11,1,1,1,0,1,1⟩,
  ⟨11,2,1,0,0,1,1⟩,
  ⟨11,2,1,0,1,1,1⟩,
  ⟨11,2,1,0,0,1,2⟩,
  ⟨11,2,1,1,0,1,1⟩,
  ⟨11,2,2,0,0,1,1⟩,
  ⟨12,1,0,1,0,1,1⟩,
  ⟨12,1,0,1,1,1,1⟩,
  ⟨12,1,0,1,0,2,1⟩,
  ⟨12,2,0,0,0,0,0⟩,
  ⟨12,2,0,0,1,0,0⟩,
  ⟨12,2,0,0,2,0,0⟩,
  ⟨12,2,0,0,3,0,0⟩,
  ⟨12,2,0,0,4,0,0⟩,
  ⟨12,2,0,0,5,0,0⟩,
  ⟨12,2,0,1,0,1,1⟩,
  ⟨12,2,0,1,1,1,1⟩,
  ⟨12,2,0,1,0,2,1⟩,
  ⟨12,2,0,2,0,1,1⟩,
  ⟨12,1,1,1,0,1,1⟩,
  ⟨12,2,1,0,0,1,1⟩,
  ⟨12,2,1,0,1,1,1⟩,
  ⟨12,2,1,0,0,1,2⟩,
  ⟨12,2,1,1,0,1,1⟩,
  ⟨12,2,2,0,0,1,1⟩,
  ⟨13,1,0,1,0,1,1⟩,
  ⟨13,1,0,1,1,1,1⟩,
  ⟨13,1,0,1,0,2,1⟩,
  ⟨13,2,0,0,0,0,0⟩,
  ⟨13,2,0,0,1,0,0⟩,
  ⟨13,2,0,0,2,0,0⟩,
  ⟨13,2,0,0,3,0,0⟩,
  ⟨13,2,0,0,4,0,0⟩,
  ⟨13,2,0,0,5,0,0⟩,
  ⟨13,2,0,1,0,1,1⟩,
  ⟨13,2,0,1,1,1,1⟩,
  ⟨13,2,0,1,0,2,1⟩,
  ⟨13,2,0,2,0,1,1⟩,
  ⟨13,1,1,1,0,1,1⟩,
  ⟨13,2,1,0,0,1,1⟩,
  ⟨13,2,1,0,1,1,1⟩,
  ⟨13,2,1,0,0,1,2⟩,
  ⟨13,2,1,1,0,1,1⟩,
  ⟨13,2,2,0,0,1,1⟩,
  ⟨14,1,0,1,0,1,1⟩,
  ⟨14,1,0,1,1,1,1⟩,
  ⟨14,1,0,1,0,2,1⟩,
  ⟨14,2,0,0,0,0,0⟩,
  ⟨14,2,0,0,1,0,0⟩,
  ⟨14,2,0,0,2,0,0⟩,
  ⟨14,2,0,0,3,0,0⟩,
  ⟨14,2,0,0,4,0,0⟩,
  ⟨14,2,0,0,5,0,0⟩,
  ⟨14,2,0,1,0,1,1⟩,
  ⟨14,2,0,1,1,1,1⟩,
  ⟨14,2,0,1,0,2,1⟩,
  ⟨14,2,0,2,0,1,1⟩,
  ⟨14,1,1,1,0,1,1⟩,
  ⟨14,2,1,0,0,1,1⟩,
  ⟨14,2,1,0,1,1,1⟩,
  ⟨14,2,1,0,0,1,2⟩,
  ⟨14,2,1,1,0,1,1⟩,
  ⟨14,2,2,0,0,1,1⟩,
  ⟨15,1,0,1,0,1,1⟩,
  ⟨15,1,0,1,1,1,1⟩,
  ⟨15,1,0,1,0,2,1⟩,
  ⟨15,2,0,0,0,0,0⟩,
  ⟨15,2,0,0,1,0,0⟩,
  ⟨15,2,0,0,2,0,0⟩,
  ⟨15,2,0,0,3,0,0⟩,
  ⟨15,2,0,0,4,0,0⟩,
  ⟨15,2,0,0,5,0,0⟩,
  ⟨15,2,0,1,0,1,1⟩,
  ⟨15,2,0,1,1,1,1⟩,
  ⟨15,2,0,1,0,2,1⟩,
  ⟨15,2,0,2,0,1,1⟩,
  ⟨15,1,1,1,0,1,1⟩,
  ⟨15,2,1,0,0,1,1⟩,
  ⟨15,2,1,0,1,1,1⟩,
  ⟨15,2,1,0,0,1,2⟩,
  ⟨15,2,1,1,0,1,1⟩,
  ⟨15,2,2,0,0,1,1⟩,
  ⟨16,1,0,1,0,1,1⟩,
  ⟨16,1,0,1,1,1,1⟩,
  ⟨16,1,0,1,0,2,1⟩,
  ⟨16,2,0,0,0,0,0⟩,
  ⟨16,2,0,0,1,0,0⟩,
  ⟨16,2,0,0,2,0,0⟩,
  ⟨16,2,0,0,3,0,0⟩,
  ⟨16,2,0,0,4,0,0⟩,
  ⟨16,2,0,0,5,0,0⟩,
  ⟨16,2,0,1,0,1,1⟩,
  ⟨16,2,0,1,1,1,1⟩,
  ⟨16,2,0,1,0,2,1⟩,
  ⟨16,2,0,2,0,1,1⟩,
  ⟨16,1,1,1,0,1,1⟩,
  ⟨16,2,1,0,0,1,1⟩,
  ⟨16,2,1,0,1,1,1⟩,
  ⟨16,2,1,0,0,1,2⟩,
  ⟨16,2,1,1,0,1,1⟩,
  ⟨16,2,2,0,0,1,1⟩,
  ⟨17,1,0,1,0,1,1⟩,
  ⟨17,1,0,1,1,1,1⟩,
  ⟨17,1,0,1,0,2,1⟩,
  ⟨17,2,0,0,0,0,0⟩,
  ⟨17,2,0,0,1,0,0⟩,
  ⟨17,2,0,0,2,0,0⟩,
  ⟨17,2,0,0,3,0,0⟩,
  ⟨17,2,0,0,4,0,0⟩,
  ⟨17,2,0,0,5,0,0⟩,
  ⟨17,2,0,1,0,1,1⟩,
  ⟨17,2,0,1,1,1,1⟩,
  ⟨17,2,0,1,0,2,1⟩,
  ⟨17,2,0,2,0,1,1⟩,
  ⟨17,1,1,1,0,1,1⟩,
  ⟨17,2,1,0,0,1,1⟩,
  ⟨17,2,1,0,1,1,1⟩,
  ⟨17,2,1,0,0,1,2⟩,
  ⟨17,2,1,1,0,1,1⟩,
  ⟨17,2,2,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 171 := by decide +kernel
def repSpec (r : Fin 171) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 171) (Fin 172) ℤ :=
  fun r j => specEntry 18 3 5 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 18 then i else 18 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 3 then j else 3 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 9, 12, 14, 17, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 32, 0, 0, 0, 0, 0, 28, 31, 33, 36, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 51, 0, 0, 0, 0, 0, 47, 50, 52, 55, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 70, 0, 0, 0, 0, 0, 66, 69, 71, 74, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 89, 0, 0, 0, 0, 0, 85, 88, 90, 93, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 108, 0, 0, 0, 0, 0, 104, 107, 109, 112, 0, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 127, 0, 0, 0, 0, 0, 123, 126, 128, 131, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 146, 0, 0, 0, 0, 0, 142, 145, 147, 150, 0, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 165, 0, 0, 0, 0, 0, 161, 164, 166, 169, 0, 170, 0, 0]
def jetTable : List Nat := [0, 1, 2, 0, 0, 3, 4, 0, 0, 0, 5, 0, 0, 0, 0, 6, 7, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 1 && y == 3 then 2 else if x == 2 && y == 1 then 3 else if x == 3 && y == 1 then 4 else 5

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 171 :=
  ⟨(collapsedBaseTable.getD (((ri * 3 + rj) * 3 + r) * 3 + dd) 0 - 1 + h) % 171, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 171 :=
  let base := groupBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0
  let off := jetTable.getD (((a.r * 3 + a.d) * 5 + pairIdx a.x a.y) * 5 + a.t) 0
  ⟨(base + off) % 171, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 171 × ℚ) :=
  specComb 18 3 5 1 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 18 3 1 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 18 3 5 1 1 1 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 18 3 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 18 3 1 1 1 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 18 ∧ rs.j < 3 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 171) : ZMod 1009 := rowScaleSpec 18 3 5 (repSpec r)
theorem rowScaleVec_ne (r : Fin 171) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 171) (j : Fin 172) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 5
        (intMod1009 (labelZ 18 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
        (tagModNat 18 (repSpec r).i) (tagModNat 3 (repSpec r).j)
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

def pivL : List Nat := [166, 121, 167, 168, 169, 170, 160, 164, 158, 159, 58, 146, 147, 148, 149, 150, 151, 152, 139, 141, 122, 123, 124, 125, 128, 126, 127, 129, 92, 93, 94, 95, 96, 97, 98, 99, 100, 33, 38, 37, 35, 34, 36, 28, 29, 30, 101, 31, 59, 60, 61, 62, 64, 63, 68, 65, 66, 67, 69, 32, 26, 27, 118, 86, 18, 19, 13, 14, 15, 16, 17, 117, 87, 142, 90, 115, 140, 85, 91, 120, 163, 53, 119, 143, 89, 116, 88, 52, 114, 51, 130, 105, 70, 39, 102, 75, 103, 76, 104, 77, 71, 40, 74, 43, 131, 72, 106, 41, 20, 73, 21, 22, 23, 25, 24, 42, 1, 0, 2, 3, 4, 5, 55, 136, 138, 112, 113, 133, 134, 49, 161, 154, 132, 50, 45, 135, 44, 7, 144, 111, 83, 57, 109, 110, 84, 145, 11, 12, 56, 107, 54, 10, 48, 153, 108, 155, 156, 157, 78, 9, 6, 81, 46, 80, 137, 165, 47, 8, 82, 79, 162]
theorem pivL_len : pivL.length = 171 := by decide +kernel
def freeL : List Nat := [171]
def invPivL : List Nat := [117, 116, 118, 119, 120, 121, 160, 137, 167, 159, 151, 146, 147, 66, 67, 68, 69, 70, 64, 65, 108, 110, 111, 112, 114, 113, 60, 61, 43, 44, 45, 47, 59, 37, 41, 40, 42, 39, 38, 93, 101, 107, 115, 103, 136, 134, 162, 166, 152, 129, 133, 89, 87, 81, 150, 122, 148, 141, 10, 48, 49, 50, 51, 53, 52, 55, 56, 57, 54, 58, 92, 100, 105, 109, 102, 95, 97, 99, 158, 169, 163, 161, 168, 140, 144, 77, 63, 72, 86, 84, 74, 78, 28, 29, 30, 31, 32, 33, 34, 35, 36, 46, 94, 96, 98, 91, 106, 149, 154, 142, 143, 139, 125, 126, 88, 75, 85, 71, 62, 82, 79, 1, 20, 21, 22, 23, 25, 26, 24, 27, 90, 104, 132, 127, 128, 135, 123, 164, 124, 18, 76, 19, 73, 83, 138, 145, 11, 12, 13, 14, 15, 16, 17, 153, 131, 155, 156, 157, 8, 9, 6, 130, 170, 80, 7, 165, 0, 2, 3, 4, 5, 171]
theorem pivotMap_ok : checkPivotMap 172 171 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 171 ⊕ Fin 1 ≃ Fin 172 := pivotEquivOfLists 172 171 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [8, 6, 27, 46, 65, 84, 103, 122, 141, 160, 23, 26, 45, 64, 83, 102, 121, 7, 140, 159, 25, 44, 63, 82, 101, 120, 139, 158, 43, 100, 62, 81, 5, 24, 119, 138, 157, 41, 98, 3, 60, 22, 79, 117, 136, 155, 53, 54, 61, 4, 42, 80, 99, 118, 137, 156, 52, 72, 91, 73, 92, 37, 71, 90, 94, 33, 75, 113, 18, 14, 170, 149, 56, 151, 15, 109, 110, 111, 34, 130, 16, 128, 129, 132, 35, 147, 148, 166, 167, 168, 48, 58, 105, 96, 29, 1, 67, 77, 124, 115, 10, 39, 86, 20, 143, 162, 134, 153, 66, 68, 112, 47, 169, 104, 36, 57, 21, 59, 146, 78, 108, 38, 50, 69, 106, 49, 19, 40, 76, 13, 17, 131, 123, 133, 51, 135, 116, 97, 32, 11, 152, 0, 142, 93, 144, 145, 125, 85, 74, 30, 150, 28, 95, 107, 154, 12, 55, 114, 2, 126, 9, 161, 127, 163, 164, 165, 87, 88, 89, 31, 70]
def invRpermL : List Nat := [141, 95, 158, 39, 49, 32, 1, 17, 0, 160, 100, 139, 155, 129, 69, 74, 80, 130, 68, 126, 103, 116, 41, 10, 33, 20, 11, 2, 151, 94, 149, 169, 138, 65, 78, 84, 114, 61, 121, 101, 127, 37, 50, 28, 21, 12, 3, 111, 90, 125, 122, 134, 56, 46, 47, 156, 72, 115, 91, 117, 40, 48, 30, 22, 13, 4, 108, 96, 109, 123, 170, 62, 57, 59, 148, 66, 128, 97, 119, 42, 51, 31, 23, 14, 5, 147, 102, 166, 167, 168, 63, 58, 60, 143, 64, 152, 93, 137, 38, 52, 29, 24, 15, 6, 113, 92, 124, 153, 120, 75, 76, 77, 110, 67, 157, 99, 136, 43, 53, 34, 25, 16, 7, 132, 98, 146, 159, 162, 81, 82, 79, 131, 83, 133, 106, 135, 44, 54, 35, 26, 18, 8, 142, 104, 144, 145, 118, 85, 86, 71, 150, 73, 140, 107, 154, 45, 55, 36, 27, 19, 9, 161, 105, 163, 164, 165, 87, 88, 89, 112, 70]
theorem rpermMap_ok : checkPermMap 171 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 171) := permOfLists 171 rpermL invRpermL rpermMap_ok



def topNat : List Nat := [19, 32, 38, 57, 69, 74, 91, 101, 104, 120, 129, 131, 145, 152, 165, 171]
private theorem topCheck_ok : checkTopListN 18 3 7 (46) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 18 3 7 (46) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 172 := by
  have := (checkTopListN_sound 18 3 7 (46) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 172) :
    columnWeight 18 3 7 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (46) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 18 3 7 (46) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 18 3 7 (46) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-9) (5) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 172) :=
  topIndices Finset.univ 18 3 7 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (46)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 172)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha





end
end Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK18L3D7.Sys0_M.top_ok
