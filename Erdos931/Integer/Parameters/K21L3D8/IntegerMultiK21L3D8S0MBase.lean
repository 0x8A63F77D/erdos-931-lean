module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M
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
  ⟨41,1,0,by decide⟩,
  ⟨43,1,0,by decide⟩,
  ⟨45,1,0,by decide⟩,
  ⟨47,1,0,by decide⟩,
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
  ⟨27,3,0,by decide⟩,
  ⟨29,3,0,by decide⟩,
  ⟨31,3,0,by decide⟩,
  ⟨1,5,0,by decide⟩,
  ⟨3,5,0,by decide⟩,
  ⟨5,5,0,by decide⟩,
  ⟨7,5,0,by decide⟩,
  ⟨9,5,0,by decide⟩,
  ⟨11,5,0,by decide⟩,
  ⟨13,5,0,by decide⟩,
  ⟨15,5,0,by decide⟩,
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
  ⟨29,1,1,by decide⟩,
  ⟨31,1,1,by decide⟩,
  ⟨33,1,1,by decide⟩,
  ⟨35,1,1,by decide⟩,
  ⟨37,1,1,by decide⟩,
  ⟨39,1,1,by decide⟩,
  ⟨41,1,1,by decide⟩,
  ⟨43,1,1,by decide⟩,
  ⟨1,3,1,by decide⟩,
  ⟨3,3,1,by decide⟩,
  ⟨5,3,1,by decide⟩,
  ⟨7,3,1,by decide⟩,
  ⟨9,3,1,by decide⟩,
  ⟨11,3,1,by decide⟩,
  ⟨13,3,1,by decide⟩,
  ⟨15,3,1,by decide⟩,
  ⟨17,3,1,by decide⟩,
  ⟨19,3,1,by decide⟩,
  ⟨21,3,1,by decide⟩,
  ⟨23,3,1,by decide⟩,
  ⟨25,3,1,by decide⟩,
  ⟨27,3,1,by decide⟩,
  ⟨1,5,1,by decide⟩,
  ⟨3,5,1,by decide⟩,
  ⟨5,5,1,by decide⟩,
  ⟨7,5,1,by decide⟩,
  ⟨9,5,1,by decide⟩,
  ⟨11,5,1,by decide⟩,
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
  ⟨35,1,2,by decide⟩,
  ⟨37,1,2,by decide⟩,
  ⟨39,1,2,by decide⟩,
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
  ⟨21,3,2,by decide⟩,
  ⟨23,3,2,by decide⟩,
  ⟨1,5,2,by decide⟩,
  ⟨3,5,2,by decide⟩,
  ⟨5,5,2,by decide⟩,
  ⟨7,5,2,by decide⟩,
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
  ⟨29,1,3,by decide⟩,
  ⟨31,1,3,by decide⟩,
  ⟨33,1,3,by decide⟩,
  ⟨35,1,3,by decide⟩,
  ⟨1,3,3,by decide⟩,
  ⟨3,3,3,by decide⟩,
  ⟨5,3,3,by decide⟩,
  ⟨7,3,3,by decide⟩,
  ⟨9,3,3,by decide⟩,
  ⟨11,3,3,by decide⟩,
  ⟨13,3,3,by decide⟩,
  ⟨15,3,3,by decide⟩,
  ⟨17,3,3,by decide⟩,
  ⟨19,3,3,by decide⟩,
  ⟨1,5,3,by decide⟩,
  ⟨3,5,3,by decide⟩,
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
  ⟨29,1,4,by decide⟩,
  ⟨31,1,4,by decide⟩,
  ⟨1,3,4,by decide⟩,
  ⟨3,3,4,by decide⟩,
  ⟨5,3,4,by decide⟩,
  ⟨7,3,4,by decide⟩,
  ⟨9,3,4,by decide⟩,
  ⟨11,3,4,by decide⟩,
  ⟨13,3,4,by decide⟩,
  ⟨15,3,4,by decide⟩,
  ⟨1,1,5,by decide⟩,
  ⟨3,1,5,by decide⟩,
  ⟨5,1,5,by decide⟩,
  ⟨7,1,5,by decide⟩,
  ⟨9,1,5,by decide⟩,
  ⟨11,1,5,by decide⟩,
  ⟨13,1,5,by decide⟩,
  ⟨15,1,5,by decide⟩,
  ⟨17,1,5,by decide⟩,
  ⟨19,1,5,by decide⟩,
  ⟨21,1,5,by decide⟩,
  ⟨23,1,5,by decide⟩,
  ⟨25,1,5,by decide⟩,
  ⟨27,1,5,by decide⟩,
  ⟨1,3,5,by decide⟩,
  ⟨3,3,5,by decide⟩,
  ⟨5,3,5,by decide⟩,
  ⟨7,3,5,by decide⟩,
  ⟨9,3,5,by decide⟩,
  ⟨11,3,5,by decide⟩
]
theorem colsList_len : colsList.length = 200 := by decide +kernel
def cols (i : Fin 200) : Col 5 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨10,1,1,1,0,1,1⟩,
  ⟨10,2,1,0,0,1,1⟩,
  ⟨10,2,1,0,1,1,1⟩,
  ⟨10,2,1,0,0,1,2⟩,
  ⟨10,2,1,1,0,1,1⟩,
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
  ⟨17,2,2,0,0,1,1⟩,
  ⟨18,1,0,1,0,1,1⟩,
  ⟨18,1,0,1,1,1,1⟩,
  ⟨18,1,0,1,0,2,1⟩,
  ⟨18,2,0,0,0,0,0⟩,
  ⟨18,2,0,0,1,0,0⟩,
  ⟨18,2,0,0,2,0,0⟩,
  ⟨18,2,0,0,3,0,0⟩,
  ⟨18,2,0,0,4,0,0⟩,
  ⟨18,2,0,0,5,0,0⟩,
  ⟨18,2,0,1,0,1,1⟩,
  ⟨18,2,0,1,1,1,1⟩,
  ⟨18,2,0,1,0,2,1⟩,
  ⟨18,2,0,2,0,1,1⟩,
  ⟨18,1,1,1,0,1,1⟩,
  ⟨18,2,1,0,0,1,1⟩,
  ⟨18,2,1,0,1,1,1⟩,
  ⟨18,2,1,0,0,1,2⟩,
  ⟨18,2,1,1,0,1,1⟩,
  ⟨18,2,2,0,0,1,1⟩,
  ⟨19,1,0,1,0,1,1⟩,
  ⟨19,1,0,1,1,1,1⟩,
  ⟨19,1,0,1,0,2,1⟩,
  ⟨19,2,0,0,0,0,0⟩,
  ⟨19,2,0,0,1,0,0⟩,
  ⟨19,2,0,0,2,0,0⟩,
  ⟨19,2,0,0,3,0,0⟩,
  ⟨19,2,0,0,4,0,0⟩,
  ⟨19,2,0,0,5,0,0⟩,
  ⟨19,2,0,1,0,1,1⟩,
  ⟨19,2,0,1,1,1,1⟩,
  ⟨19,2,0,1,0,2,1⟩,
  ⟨19,2,0,2,0,1,1⟩,
  ⟨19,1,1,1,0,1,1⟩,
  ⟨19,2,1,0,0,1,1⟩,
  ⟨19,2,1,0,1,1,1⟩,
  ⟨19,2,1,0,0,1,2⟩,
  ⟨19,2,1,1,0,1,1⟩,
  ⟨19,2,2,0,0,1,1⟩,
  ⟨20,1,0,1,0,1,1⟩,
  ⟨20,1,0,1,1,1,1⟩,
  ⟨20,1,0,1,0,2,1⟩,
  ⟨20,2,0,0,0,0,0⟩,
  ⟨20,2,0,0,1,0,0⟩,
  ⟨20,2,0,0,2,0,0⟩,
  ⟨20,2,0,0,3,0,0⟩,
  ⟨20,2,0,0,4,0,0⟩,
  ⟨20,2,0,0,5,0,0⟩,
  ⟨20,2,0,1,0,1,1⟩,
  ⟨20,2,0,1,1,1,1⟩,
  ⟨20,2,0,1,0,2,1⟩,
  ⟨20,2,0,2,0,1,1⟩,
  ⟨20,1,1,1,0,1,1⟩,
  ⟨20,2,1,0,0,1,1⟩,
  ⟨20,2,1,0,1,1,1⟩,
  ⟨20,2,1,0,0,1,2⟩,
  ⟨20,2,1,1,0,1,1⟩,
  ⟨20,2,2,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 195 := by decide +kernel
def repSpec (r : Fin 195) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 195) (Fin 200) ℤ :=
  fun r j => specEntry 21 3 5 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 21 then i else 21 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 3 then j else 3 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 18, 0, 0, 0, 0, 0, 14, 17, 19, 22, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 37, 0, 0, 0, 0, 0, 33, 36, 38, 41, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 56, 0, 0, 0, 0, 0, 52, 55, 57, 60, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 75, 0, 0, 0, 0, 0, 71, 74, 76, 79, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81, 0, 0, 94, 0, 0, 0, 0, 0, 90, 93, 95, 98, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 113, 0, 0, 0, 0, 0, 109, 112, 114, 117, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 132, 0, 0, 0, 0, 0, 128, 131, 133, 136, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 151, 0, 0, 0, 0, 0, 147, 150, 152, 155, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 157, 0, 0, 170, 0, 0, 0, 0, 0, 166, 169, 171, 174, 0, 175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 176, 0, 0, 189, 0, 0, 0, 0, 0, 185, 188, 190, 193, 0, 194, 0, 0]
def jetTable : List Nat := [0, 1, 2, 0, 0, 3, 4, 0, 0, 0, 5, 0, 0, 0, 0, 6, 7, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 1 && y == 3 then 2 else if x == 2 && y == 1 then 3 else if x == 3 && y == 1 then 4 else 5

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 195 :=
  ⟨(collapsedBaseTable.getD (((ri * 3 + rj) * 3 + r) * 3 + dd) 0 - 1 + h) % 195, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 195 :=
  let base := groupBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0
  let off := jetTable.getD (((a.r * 3 + a.d) * 5 + pairIdx a.x a.y) * 5 + a.t) 0
  ⟨(base + off) % 195, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 195 × ℚ) :=
  specComb 21 3 5 1 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 21 3 1 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 21 3 5 1 1 1 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 21 3 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 21 3 1 1 1 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 21 ∧ rs.j < 3 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 195) : ZMod 1009 := rowScaleSpec 21 3 5 (repSpec r)
theorem rowScaleVec_ne (r : Fin 195) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 195) (j : Fin 200) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 5
        (intMod1009 (labelZ 21 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
        (tagModNat 21 (repSpec r).i) (tagModNat 3 (repSpec r).j)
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

def pivL : List Nat := [0, 24, 40, 70, 110, 195, 194, 182, 190, 183, 191, 184, 185, 186, 192, 173, 174, 175, 176, 177, 178, 179, 172, 164, 165, 145, 146, 147, 148, 149, 150, 151, 152, 153, 144, 84, 122, 154, 155, 111, 115, 116, 112, 113, 114, 117, 118, 119, 120, 121, 123, 124, 125, 75, 89, 71, 85, 72, 86, 77, 73, 74, 76, 78, 80, 79, 81, 82, 83, 87, 88, 65, 106, 62, 107, 104, 64, 33, 35, 63, 39, 44, 69, 28, 42, 26, 45, 67, 29, 43, 102, 27, 38, 41, 30, 47, 36, 37, 34, 32, 21, 23, 17, 22, 16, 18, 19, 20, 68, 109, 143, 170, 136, 137, 105, 189, 168, 187, 167, 138, 140, 25, 31, 46, 142, 171, 98, 54, 93, 141, 130, 126, 91, 135, 95, 133, 131, 127, 162, 92, 139, 129, 50, 59, 101, 181, 3, 160, 52, 97, 96, 99, 134, 132, 12, 8, 49, 169, 158, 56, 61, 48, 13, 11, 51, 156, 166, 55, 60, 128, 159, 108, 7, 15, 57, 90, 66, 53, 4, 163, 180, 1, 103, 9, 58, 157, 94, 100, 188, 2, 161, 10, 14, 6, 5]
theorem pivL_len : pivL.length = 195 := by decide +kernel
def freeL : List Nat := [193, 196, 197, 198, 199]
def invPivL : List Nat := [0, 181, 189, 146, 178, 194, 193, 172, 155, 183, 191, 163, 154, 162, 192, 173, 104, 102, 105, 106, 107, 100, 103, 101, 1, 121, 85, 91, 83, 88, 94, 122, 99, 77, 98, 78, 96, 97, 92, 80, 2, 93, 84, 89, 81, 86, 123, 95, 161, 156, 142, 164, 148, 177, 127, 167, 159, 174, 184, 143, 168, 160, 73, 79, 76, 71, 176, 87, 108, 82, 3, 55, 57, 60, 61, 53, 62, 59, 63, 65, 64, 66, 67, 68, 35, 56, 58, 69, 70, 54, 175, 132, 139, 128, 186, 134, 150, 149, 126, 151, 187, 144, 90, 182, 75, 114, 72, 74, 171, 109, 4, 39, 42, 43, 44, 40, 41, 45, 46, 47, 48, 49, 36, 50, 51, 52, 131, 137, 169, 141, 130, 136, 153, 135, 152, 133, 112, 113, 119, 140, 120, 129, 124, 110, 34, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 165, 185, 158, 170, 147, 190, 138, 179, 23, 24, 166, 118, 116, 157, 111, 125, 22, 15, 16, 17, 18, 19, 20, 21, 180, 145, 7, 9, 11, 12, 13, 117, 188, 115, 8, 10, 14, 195, 6, 5, 196, 197, 198, 199]
theorem pivotMap_ok : checkPivotMap 200 195 5 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 195 ⊕ Fin 5 ≃ Fin 200 := pivotEquivOfLists 200 195 5 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 3, 4, 1, 2, 13, 32, 51, 70, 89, 108, 127, 146, 165, 184, 31, 50, 69, 88, 107, 126, 145, 12, 164, 183, 30, 49, 68, 87, 106, 125, 11, 144, 163, 182, 36, 74, 55, 150, 48, 29, 67, 86, 105, 10, 124, 143, 162, 181, 58, 17, 93, 112, 66, 131, 104, 169, 161, 188, 85, 28, 9, 123, 142, 47, 180, 77, 96, 115, 72, 53, 39, 20, 134, 153, 172, 191, 8, 135, 133, 84, 40, 38, 187, 179, 35, 59, 57, 92, 97, 95, 41, 103, 27, 116, 122, 78, 141, 46, 154, 21, 160, 173, 65, 192, 118, 175, 137, 114, 19, 152, 171, 190, 76, 61, 80, 42, 99, 156, 23, 194, 60, 79, 136, 25, 139, 63, 44, 6, 82, 158, 101, 177, 120, 73, 91, 132, 151, 56, 100, 185, 15, 148, 54, 159, 45, 62, 147, 43, 94, 117, 109, 121, 33, 129, 155, 16, 166, 130, 128, 5, 110, 18, 149, 75, 24, 157, 167, 174, 138, 71, 111, 119, 102, 34, 81, 176, 22, 178, 7, 64, 170, 168, 98, 14, 140, 186, 83, 26, 189, 52, 113, 37, 193, 90]
def invRpermL : List Nat := [0, 3, 4, 1, 2, 160, 128, 179, 77, 61, 44, 31, 22, 5, 184, 141, 156, 50, 162, 109, 72, 100, 177, 119, 165, 124, 188, 93, 60, 40, 25, 15, 6, 153, 174, 85, 35, 192, 82, 71, 81, 91, 116, 148, 127, 145, 98, 64, 39, 26, 16, 7, 190, 70, 143, 37, 138, 87, 49, 86, 121, 114, 146, 126, 180, 103, 53, 41, 27, 17, 8, 170, 69, 134, 36, 164, 113, 66, 96, 122, 115, 175, 129, 187, 80, 59, 42, 28, 18, 9, 194, 135, 88, 51, 149, 90, 67, 89, 183, 117, 139, 131, 173, 92, 55, 43, 29, 19, 10, 151, 161, 171, 52, 191, 108, 68, 94, 150, 105, 172, 133, 152, 95, 62, 45, 30, 20, 11, 159, 154, 158, 54, 136, 79, 73, 78, 123, 107, 169, 125, 185, 97, 63, 46, 32, 21, 12, 147, 142, 163, 38, 137, 110, 74, 99, 155, 118, 166, 130, 144, 101, 57, 47, 33, 23, 13, 157, 167, 182, 56, 181, 111, 75, 102, 168, 106, 176, 132, 178, 84, 65, 48, 34, 24, 14, 140, 186, 83, 58, 189, 112, 76, 104, 193, 120]
theorem rpermMap_ok : checkPermMap 195 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 195) := permOfLists 195 rpermL invRpermL rpermMap_ok



def topNat : List Nat := [23, 39, 47, 69, 83, 89, 109, 121, 125, 143, 153, 155, 171, 179, 193, 199]
private theorem topCheck_ok : checkTopListN 21 3 8 (55) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 21 3 8 (55) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 200 := by
  have := (checkTopListN_sound 21 3 8 (55) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 200) :
    columnWeight 21 3 8 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (55) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 21 3 8 (55) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 21 3 8 (55) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-9) (5) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 200) :=
  topIndices Finset.univ 21 3 8 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (55)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 200)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha





end
end Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK21L3D8.Sys0_M.top_ok
