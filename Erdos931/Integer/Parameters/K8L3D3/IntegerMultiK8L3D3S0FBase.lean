module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsList : List (Col 7) :=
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
  ⟨1,3,0,by decide⟩,
  ⟨3,3,0,by decide⟩,
  ⟨5,3,0,by decide⟩,
  ⟨7,3,0,by decide⟩,
  ⟨9,3,0,by decide⟩,
  ⟨11,3,0,by decide⟩,
  ⟨13,3,0,by decide⟩,
  ⟨15,3,0,by decide⟩,
  ⟨1,5,0,by decide⟩,
  ⟨3,5,0,by decide⟩,
  ⟨5,5,0,by decide⟩,
  ⟨7,5,0,by decide⟩,
  ⟨9,5,0,by decide⟩,
  ⟨1,7,0,by decide⟩,
  ⟨3,7,0,by decide⟩,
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
  ⟨0,3,1,by decide⟩,
  ⟨2,3,1,by decide⟩,
  ⟨4,3,1,by decide⟩,
  ⟨6,3,1,by decide⟩,
  ⟨8,3,1,by decide⟩,
  ⟨10,3,1,by decide⟩,
  ⟨12,3,1,by decide⟩,
  ⟨14,3,1,by decide⟩,
  ⟨0,5,1,by decide⟩,
  ⟨2,5,1,by decide⟩,
  ⟨4,5,1,by decide⟩,
  ⟨6,5,1,by decide⟩,
  ⟨8,5,1,by decide⟩,
  ⟨0,7,1,by decide⟩,
  ⟨2,7,1,by decide⟩,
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
  ⟨1,3,2,by decide⟩,
  ⟨3,3,2,by decide⟩,
  ⟨5,3,2,by decide⟩,
  ⟨7,3,2,by decide⟩,
  ⟨9,3,2,by decide⟩,
  ⟨11,3,2,by decide⟩,
  ⟨13,3,2,by decide⟩,
  ⟨1,5,2,by decide⟩,
  ⟨3,5,2,by decide⟩,
  ⟨5,5,2,by decide⟩,
  ⟨7,5,2,by decide⟩,
  ⟨1,7,2,by decide⟩,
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
  ⟨0,7,3,by decide⟩,
  ⟨1,1,4,by decide⟩,
  ⟨3,1,4,by decide⟩,
  ⟨5,1,4,by decide⟩,
  ⟨7,1,4,by decide⟩,
  ⟨9,1,4,by decide⟩,
  ⟨11,1,4,by decide⟩,
  ⟨13,1,4,by decide⟩,
  ⟨15,1,4,by decide⟩,
  ⟨17,1,4,by decide⟩,
  ⟨1,3,4,by decide⟩,
  ⟨3,3,4,by decide⟩,
  ⟨5,3,4,by decide⟩,
  ⟨7,3,4,by decide⟩,
  ⟨9,3,4,by decide⟩,
  ⟨11,3,4,by decide⟩,
  ⟨1,5,4,by decide⟩,
  ⟨3,5,4,by decide⟩,
  ⟨5,5,4,by decide⟩,
  ⟨0,1,5,by decide⟩,
  ⟨2,1,5,by decide⟩,
  ⟨4,1,5,by decide⟩,
  ⟨6,1,5,by decide⟩,
  ⟨8,1,5,by decide⟩,
  ⟨10,1,5,by decide⟩,
  ⟨12,1,5,by decide⟩,
  ⟨14,1,5,by decide⟩,
  ⟨16,1,5,by decide⟩,
  ⟨0,3,5,by decide⟩,
  ⟨2,3,5,by decide⟩,
  ⟨4,3,5,by decide⟩,
  ⟨6,3,5,by decide⟩,
  ⟨8,3,5,by decide⟩,
  ⟨10,3,5,by decide⟩,
  ⟨0,5,5,by decide⟩,
  ⟨2,5,5,by decide⟩,
  ⟨4,5,5,by decide⟩,
  ⟨1,1,6,by decide⟩,
  ⟨3,1,6,by decide⟩,
  ⟨5,1,6,by decide⟩,
  ⟨7,1,6,by decide⟩,
  ⟨9,1,6,by decide⟩,
  ⟨11,1,6,by decide⟩,
  ⟨13,1,6,by decide⟩,
  ⟨15,1,6,by decide⟩,
  ⟨1,3,6,by decide⟩,
  ⟨3,3,6,by decide⟩,
  ⟨5,3,6,by decide⟩,
  ⟨7,3,6,by decide⟩,
  ⟨9,3,6,by decide⟩,
  ⟨1,5,6,by decide⟩,
  ⟨3,5,6,by decide⟩,
  ⟨0,1,7,by decide⟩,
  ⟨2,1,7,by decide⟩,
  ⟨4,1,7,by decide⟩,
  ⟨6,1,7,by decide⟩,
  ⟨8,1,7,by decide⟩,
  ⟨10,1,7,by decide⟩,
  ⟨12,1,7,by decide⟩,
  ⟨14,1,7,by decide⟩,
  ⟨0,3,7,by decide⟩,
  ⟨2,3,7,by decide⟩,
  ⟨4,3,7,by decide⟩,
  ⟨6,3,7,by decide⟩,
  ⟨8,3,7,by decide⟩,
  ⟨0,5,7,by decide⟩,
  ⟨2,5,7,by decide⟩
]
theorem colsList_len : colsList.length = 162 := by decide +kernel
def cols (i : Fin 162) : Col 7 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨4,1,0,1,0,1,1⟩,
  ⟨4,1,0,1,1,1,1⟩,
  ⟨4,1,0,1,2,1,1⟩,
  ⟨4,1,0,1,0,1,2⟩,
  ⟨4,1,0,1,0,2,1⟩,
  ⟨4,1,0,3,0,1,1⟩,
  ⟨4,2,0,0,0,0,0⟩,
  ⟨4,2,0,0,1,0,0⟩,
  ⟨4,2,0,0,2,0,0⟩,
  ⟨4,2,0,0,3,0,0⟩,
  ⟨4,2,0,0,4,0,0⟩,
  ⟨4,2,0,0,5,0,0⟩,
  ⟨4,2,0,0,6,0,0⟩,
  ⟨4,2,0,0,7,0,0⟩,
  ⟨4,2,0,1,0,1,1⟩,
  ⟨4,2,0,1,1,1,1⟩,
  ⟨4,2,0,1,2,1,1⟩,
  ⟨4,2,0,1,0,1,2⟩,
  ⟨4,2,0,1,0,2,1⟩,
  ⟨4,2,0,2,0,1,1⟩,
  ⟨4,2,0,2,1,1,1⟩,
  ⟨4,2,0,3,0,1,1⟩,
  ⟨4,1,1,1,0,1,1⟩,
  ⟨4,1,1,1,1,1,1⟩,
  ⟨4,2,1,0,0,1,1⟩,
  ⟨4,2,1,0,1,1,1⟩,
  ⟨4,2,1,0,2,1,1⟩,
  ⟨4,2,1,0,0,1,2⟩,
  ⟨4,2,1,0,1,1,2⟩,
  ⟨4,2,1,0,0,1,3⟩,
  ⟨4,2,1,1,0,1,1⟩,
  ⟨4,2,1,1,1,1,1⟩,
  ⟨4,2,1,2,0,1,1⟩,
  ⟨4,1,2,1,0,1,1⟩,
  ⟨4,2,2,0,0,1,1⟩,
  ⟨4,2,2,0,1,1,1⟩,
  ⟨4,2,2,0,0,1,2⟩,
  ⟨4,2,2,1,0,1,1⟩,
  ⟨4,2,3,0,0,1,1⟩,
  ⟨5,1,0,1,0,1,1⟩,
  ⟨5,1,0,1,1,1,1⟩,
  ⟨5,1,0,1,2,1,1⟩,
  ⟨5,1,0,1,0,1,2⟩,
  ⟨5,1,0,1,0,2,1⟩,
  ⟨5,1,0,3,0,1,1⟩,
  ⟨5,2,0,0,0,0,0⟩,
  ⟨5,2,0,0,1,0,0⟩,
  ⟨5,2,0,0,2,0,0⟩,
  ⟨5,2,0,0,3,0,0⟩,
  ⟨5,2,0,0,4,0,0⟩,
  ⟨5,2,0,0,5,0,0⟩,
  ⟨5,2,0,0,6,0,0⟩,
  ⟨5,2,0,0,7,0,0⟩,
  ⟨5,2,0,1,0,1,1⟩,
  ⟨5,2,0,1,1,1,1⟩,
  ⟨5,2,0,1,2,1,1⟩,
  ⟨5,2,0,1,0,1,2⟩,
  ⟨5,2,0,1,0,2,1⟩,
  ⟨5,2,0,2,0,1,1⟩,
  ⟨5,2,0,2,1,1,1⟩,
  ⟨5,2,0,3,0,1,1⟩,
  ⟨5,1,1,1,0,1,1⟩,
  ⟨5,1,1,1,1,1,1⟩,
  ⟨5,2,1,0,0,1,1⟩,
  ⟨5,2,1,0,1,1,1⟩,
  ⟨5,2,1,0,2,1,1⟩,
  ⟨5,2,1,0,0,1,2⟩,
  ⟨5,2,1,0,1,1,2⟩,
  ⟨5,2,1,0,0,1,3⟩,
  ⟨5,2,1,1,0,1,1⟩,
  ⟨5,2,1,1,1,1,1⟩,
  ⟨5,2,1,2,0,1,1⟩,
  ⟨5,1,2,1,0,1,1⟩,
  ⟨5,2,2,0,0,1,1⟩,
  ⟨5,2,2,0,1,1,1⟩,
  ⟨5,2,2,0,0,1,2⟩,
  ⟨5,2,2,1,0,1,1⟩,
  ⟨5,2,3,0,0,1,1⟩,
  ⟨6,1,0,1,0,1,1⟩,
  ⟨6,1,0,1,1,1,1⟩,
  ⟨6,1,0,1,2,1,1⟩,
  ⟨6,1,0,1,0,1,2⟩,
  ⟨6,1,0,1,0,2,1⟩,
  ⟨6,1,0,3,0,1,1⟩,
  ⟨6,2,0,0,0,0,0⟩,
  ⟨6,2,0,0,1,0,0⟩,
  ⟨6,2,0,0,2,0,0⟩,
  ⟨6,2,0,0,3,0,0⟩,
  ⟨6,2,0,0,4,0,0⟩,
  ⟨6,2,0,0,5,0,0⟩,
  ⟨6,2,0,0,6,0,0⟩,
  ⟨6,2,0,0,7,0,0⟩,
  ⟨6,2,0,1,0,1,1⟩,
  ⟨6,2,0,1,1,1,1⟩,
  ⟨6,2,0,1,2,1,1⟩,
  ⟨6,2,0,1,0,1,2⟩,
  ⟨6,2,0,1,0,2,1⟩,
  ⟨6,2,0,2,0,1,1⟩,
  ⟨6,2,0,2,1,1,1⟩,
  ⟨6,2,0,3,0,1,1⟩,
  ⟨6,1,1,1,0,1,1⟩,
  ⟨6,1,1,1,1,1,1⟩,
  ⟨6,2,1,0,0,1,1⟩,
  ⟨6,2,1,0,1,1,1⟩,
  ⟨6,2,1,0,2,1,1⟩,
  ⟨6,2,1,0,0,1,2⟩,
  ⟨6,2,1,0,1,1,2⟩,
  ⟨6,2,1,0,0,1,3⟩,
  ⟨6,2,1,1,0,1,1⟩,
  ⟨6,2,1,1,1,1,1⟩,
  ⟨6,2,1,2,0,1,1⟩,
  ⟨6,1,2,1,0,1,1⟩,
  ⟨6,2,2,0,0,1,1⟩,
  ⟨6,2,2,0,1,1,1⟩,
  ⟨6,2,2,0,0,1,2⟩,
  ⟨6,2,2,1,0,1,1⟩,
  ⟨6,2,3,0,0,1,1⟩,
  ⟨7,1,0,1,0,1,1⟩,
  ⟨7,1,0,1,1,1,1⟩,
  ⟨7,1,0,1,2,1,1⟩,
  ⟨7,1,0,1,0,1,2⟩,
  ⟨7,1,0,1,0,2,1⟩,
  ⟨7,1,0,3,0,1,1⟩,
  ⟨7,2,0,0,0,0,0⟩,
  ⟨7,2,0,0,1,0,0⟩,
  ⟨7,2,0,0,2,0,0⟩,
  ⟨7,2,0,0,3,0,0⟩,
  ⟨7,2,0,0,4,0,0⟩,
  ⟨7,2,0,0,5,0,0⟩,
  ⟨7,2,0,0,6,0,0⟩,
  ⟨7,2,0,0,7,0,0⟩,
  ⟨7,2,0,1,0,1,1⟩,
  ⟨7,2,0,1,1,1,1⟩,
  ⟨7,2,0,1,2,1,1⟩,
  ⟨7,2,0,1,0,1,2⟩,
  ⟨7,2,0,1,0,2,1⟩,
  ⟨7,2,0,2,0,1,1⟩,
  ⟨7,2,0,2,1,1,1⟩,
  ⟨7,2,0,3,0,1,1⟩,
  ⟨7,1,1,1,0,1,1⟩,
  ⟨7,1,1,1,1,1,1⟩,
  ⟨7,2,1,0,0,1,1⟩,
  ⟨7,2,1,0,1,1,1⟩,
  ⟨7,2,1,0,2,1,1⟩,
  ⟨7,2,1,0,0,1,2⟩,
  ⟨7,2,1,0,1,1,2⟩,
  ⟨7,2,1,0,0,1,3⟩,
  ⟨7,2,1,1,0,1,1⟩,
  ⟨7,2,1,1,1,1,1⟩,
  ⟨7,2,1,2,0,1,1⟩,
  ⟨7,1,2,1,0,1,1⟩,
  ⟨7,2,2,0,0,1,1⟩,
  ⟨7,2,2,0,1,1,1⟩,
  ⟨7,2,2,0,0,1,2⟩,
  ⟨7,2,2,1,0,1,1⟩,
  ⟨7,2,3,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 156 := by decide +kernel
def repSpec (r : Fin 156) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 156) (Fin 162) ℤ :=
  fun r j => specEntry 8 3 7 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 8 then i else 8 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 3 then j else 3 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 22, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 14, 19, 21, 24, 30, 32, 0, 34, 37, 0, 0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 0, 44, 0, 61, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 53, 58, 60, 63, 69, 71, 0, 73, 76, 0, 0, 77, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 0, 83, 0, 100, 0, 0, 0, 111, 0, 0, 0, 0, 0, 0, 0, 92, 97, 99, 102, 108, 110, 0, 112, 115, 0, 0, 116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 117, 0, 122, 0, 139, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 131, 136, 138, 141, 147, 149, 0, 151, 154, 0, 0, 155, 0, 0, 0]
def jetTable : List Nat := [0, 1, 2, 3, 0, 0, 0, 4, 5, 6, 0, 0, 0, 0, 7, 8, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 10, 11, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 3, 4, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 1 && y == 3 then 2 else if x == 1 && y == 4 then 3 else if x == 2 && y == 1 then 4 else 5

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 3 + a.j) * 4 + a.r) * 4 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 156 :=
  ⟨(collapsedBaseTable.getD (((ri * 3 + rj) * 4 + r) * 4 + dd) 0 - 1 + h) % 156, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 156 :=
  let base := groupBaseTable.getD (((a.i * 3 + a.j) * 4 + a.r) * 4 + a.d) 0
  let off := jetTable.getD (((a.r * 4 + a.d) * 5 + pairIdx a.x a.y) * 7 + a.t) 0
  ⟨(base + off) % 156, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 156 × ℚ) :=
  specComb 8 3 7 1 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 8 3 1 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 8 3 7 2 1 1 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 8 3 2 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 8 3 2 1 1 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 8 ∧ rs.j < 3 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 156) : ZMod 1009 := rowScaleSpec 8 3 7 (repSpec r)
theorem rowScaleVec_ne (r : Fin 156) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 156) (j : Fin 162) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 7
        (intMod1009 (labelZ 8 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
        (tagModNat 8 (repSpec r).i) (tagModNat 3 (repSpec r).j)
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

def pivL : List Nat := [155, 129, 148, 149, 150, 91, 45, 145, 146, 142, 143, 19, 130, 131, 126, 20, 21, 22, 111, 112, 113, 108, 92, 93, 94, 46, 47, 48, 69, 70, 71, 72, 37, 84, 123, 23, 11, 74, 26, 50, 0, 24, 114, 147, 49, 151, 152, 153, 154, 25, 1, 2, 3, 4, 75, 76, 77, 28, 115, 54, 29, 116, 55, 27, 117, 96, 30, 51, 12, 95, 38, 73, 133, 62, 15, 14, 85, 124, 86, 87, 41, 65, 105, 106, 107, 63, 64, 125, 140, 39, 13, 141, 40, 97, 98, 99, 132, 134, 135, 52, 53, 109, 100, 5, 16, 18, 7, 9, 17, 10, 8, 6, 36, 57, 67, 58, 103, 118, 81, 119, 120, 102, 122, 34, 56, 89, 59, 127, 139, 60, 68, 79, 78, 31, 44, 137, 136, 88, 138, 128, 80, 121, 33, 101, 144, 83, 110, 43, 42, 32, 61, 82, 35, 90, 66, 104]
theorem pivL_len : pivL.length = 156 := by decide +kernel
def freeL : List Nat := [156, 157, 158, 159, 160, 161]
def invPivL : List Nat := [40, 50, 51, 52, 53, 103, 111, 106, 110, 107, 109, 36, 68, 90, 75, 74, 104, 108, 105, 11, 15, 16, 17, 35, 41, 49, 38, 63, 57, 60, 66, 133, 149, 142, 123, 152, 112, 32, 70, 89, 92, 80, 148, 147, 134, 6, 25, 26, 27, 44, 39, 67, 99, 100, 59, 62, 124, 113, 115, 126, 129, 150, 73, 85, 86, 81, 154, 114, 130, 28, 29, 30, 31, 71, 37, 54, 55, 56, 132, 131, 140, 118, 151, 145, 33, 76, 78, 79, 137, 125, 153, 5, 22, 23, 24, 69, 65, 93, 94, 95, 102, 143, 121, 116, 155, 82, 83, 84, 21, 101, 146, 18, 19, 20, 42, 58, 61, 64, 117, 119, 120, 141, 122, 34, 77, 87, 14, 127, 139, 1, 12, 13, 96, 72, 97, 98, 136, 135, 138, 128, 88, 91, 9, 10, 144, 7, 8, 43, 2, 3, 4, 45, 46, 47, 48, 0, 156, 157, 158, 159, 160, 161]
theorem pivotMap_ok : checkPivotMap 162 156 6 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 156 ⊕ Fin 6 ≃ Fin 162 := pivotEquivOfLists 162 156 6 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [13, 11, 52, 91, 130, 9, 7, 12, 51, 90, 129, 6, 50, 89, 128, 45, 84, 123, 49, 88, 127, 10, 48, 87, 126, 46, 85, 124, 47, 8, 86, 125, 44, 83, 5, 36, 122, 41, 40, 54, 42, 56, 43, 39, 25, 28, 65, 104, 143, 154, 3, 81, 117, 61, 80, 2, 119, 78, 79, 82, 0, 1, 4, 118, 120, 121, 23, 31, 59, 57, 58, 60, 53, 55, 98, 20, 16, 94, 133, 93, 15, 132, 137, 70, 109, 148, 30, 69, 134, 71, 92, 17, 131, 101, 62, 140, 100, 33, 111, 72, 139, 26, 22, 150, 114, 144, 108, 32, 73, 63, 19, 38, 112, 113, 147, 115, 116, 75, 76, 37, 64, 107, 35, 99, 27, 110, 106, 24, 14, 21, 77, 34, 29, 66, 67, 135, 136, 68, 138, 96, 95, 74, 142, 102, 105, 145, 146, 141, 97, 149, 103, 151, 152, 153, 18, 155]
def invRpermL : List Nat := [60, 61, 55, 50, 62, 34, 11, 6, 29, 5, 21, 1, 7, 0, 128, 80, 76, 91, 154, 110, 75, 129, 102, 66, 127, 44, 101, 124, 45, 132, 86, 67, 107, 97, 131, 122, 35, 119, 111, 43, 38, 37, 40, 42, 32, 15, 25, 28, 22, 18, 12, 8, 2, 72, 39, 73, 41, 69, 70, 68, 71, 53, 94, 109, 120, 46, 133, 134, 137, 87, 83, 89, 99, 108, 141, 117, 118, 130, 57, 58, 54, 51, 59, 33, 16, 26, 30, 23, 19, 13, 9, 3, 90, 79, 77, 140, 139, 148, 74, 123, 96, 93, 143, 150, 47, 144, 126, 121, 106, 84, 125, 98, 112, 113, 104, 115, 116, 52, 63, 56, 64, 65, 36, 17, 27, 31, 24, 20, 14, 10, 4, 92, 81, 78, 88, 135, 136, 82, 138, 100, 95, 147, 142, 48, 105, 145, 146, 114, 85, 149, 103, 151, 152, 153, 49, 155]
theorem rpermMap_ok : checkPermMap 156 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 156) := permOfLists 156 rpermL invRpermL rpermMap_ok



def topNat : List Nat := [10, 18, 23, 25, 36, 44, 49, 51, 61, 68, 72, 73, 83, 90, 94, 95, 104, 110, 113, 122, 128, 131, 139, 144, 146, 154, 159, 161]
private theorem topCheck_ok : checkTopListN 8 3 3 (24) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 8 3 3 (24) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 162 := by
  have := (checkTopListN_sound 8 3 3 (24) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 162) :
    columnWeight 8 3 3 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (24) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 8 3 3 (24) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 8 3 3 (24) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-13) (7) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 162) :=
  topIndices Finset.univ 8 3 3 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (24)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 162)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha





end
end Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F

#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK8L3D3.Sys0_F.top_ok
