module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M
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
  ⟨49,1,0,by decide⟩,
  ⟨51,1,0,by decide⟩,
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
  ⟨33,3,0,by decide⟩,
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
  ⟨45,1,1,by decide⟩,
  ⟨47,1,1,by decide⟩,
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
  ⟨29,3,1,by decide⟩,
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
  ⟨41,1,2,by decide⟩,
  ⟨43,1,2,by decide⟩,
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
  ⟨25,3,2,by decide⟩,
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
  ⟨37,1,3,by decide⟩,
  ⟨39,1,3,by decide⟩,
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
  ⟨21,3,3,by decide⟩,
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
  ⟨33,1,4,by decide⟩,
  ⟨35,1,4,by decide⟩,
  ⟨1,3,4,by decide⟩,
  ⟨3,3,4,by decide⟩,
  ⟨5,3,4,by decide⟩,
  ⟨7,3,4,by decide⟩,
  ⟨9,3,4,by decide⟩,
  ⟨11,3,4,by decide⟩,
  ⟨13,3,4,by decide⟩,
  ⟨15,3,4,by decide⟩,
  ⟨17,3,4,by decide⟩,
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
  ⟨29,1,5,by decide⟩,
  ⟨31,1,5,by decide⟩,
  ⟨1,3,5,by decide⟩,
  ⟨3,3,5,by decide⟩,
  ⟨5,3,5,by decide⟩,
  ⟨7,3,5,by decide⟩,
  ⟨9,3,5,by decide⟩,
  ⟨11,3,5,by decide⟩,
  ⟨13,3,5,by decide⟩
]
theorem colsList_len : colsList.length = 218 := by decide +kernel
def cols (i : Fin 218) : Col 5 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
  ⟨11,1,1,1,0,1,1⟩,
  ⟨11,2,1,0,0,1,1⟩,
  ⟨11,2,1,0,1,1,1⟩,
  ⟨11,2,1,0,0,1,2⟩,
  ⟨11,2,1,1,0,1,1⟩,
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
  ⟨20,2,2,0,0,1,1⟩,
  ⟨21,1,0,1,0,1,1⟩,
  ⟨21,1,0,1,1,1,1⟩,
  ⟨21,1,0,1,0,2,1⟩,
  ⟨21,2,0,0,0,0,0⟩,
  ⟨21,2,0,0,1,0,0⟩,
  ⟨21,2,0,0,2,0,0⟩,
  ⟨21,2,0,0,3,0,0⟩,
  ⟨21,2,0,0,4,0,0⟩,
  ⟨21,2,0,0,5,0,0⟩,
  ⟨21,2,0,1,0,1,1⟩,
  ⟨21,2,0,1,1,1,1⟩,
  ⟨21,2,0,1,0,2,1⟩,
  ⟨21,2,0,2,0,1,1⟩,
  ⟨21,1,1,1,0,1,1⟩,
  ⟨21,2,1,0,0,1,1⟩,
  ⟨21,2,1,0,1,1,1⟩,
  ⟨21,2,1,0,0,1,2⟩,
  ⟨21,2,1,1,0,1,1⟩,
  ⟨21,2,2,0,0,1,1⟩,
  ⟨22,1,0,1,0,1,1⟩,
  ⟨22,1,0,1,1,1,1⟩,
  ⟨22,1,0,1,0,2,1⟩,
  ⟨22,2,0,0,0,0,0⟩,
  ⟨22,2,0,0,1,0,0⟩,
  ⟨22,2,0,0,2,0,0⟩,
  ⟨22,2,0,0,3,0,0⟩,
  ⟨22,2,0,0,4,0,0⟩,
  ⟨22,2,0,0,5,0,0⟩,
  ⟨22,2,0,1,0,1,1⟩,
  ⟨22,2,0,1,1,1,1⟩,
  ⟨22,2,0,1,0,2,1⟩,
  ⟨22,2,0,2,0,1,1⟩,
  ⟨22,1,1,1,0,1,1⟩,
  ⟨22,2,1,0,0,1,1⟩,
  ⟨22,2,1,0,1,1,1⟩,
  ⟨22,2,1,0,0,1,2⟩,
  ⟨22,2,1,1,0,1,1⟩,
  ⟨22,2,2,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 214 := by decide +kernel
def repSpec (r : Fin 214) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 214) (Fin 218) ℤ :=
  fun r j => specEntry 23 3 5 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 23 then i else 23 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 3 then j else 3 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 199, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 18, 0, 0, 0, 0, 0, 14, 17, 19, 22, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 37, 0, 0, 0, 0, 0, 33, 36, 38, 41, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 56, 0, 0, 0, 0, 0, 52, 55, 57, 60, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 75, 0, 0, 0, 0, 0, 71, 74, 76, 79, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81, 0, 0, 94, 0, 0, 0, 0, 0, 90, 93, 95, 98, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 113, 0, 0, 0, 0, 0, 109, 112, 114, 117, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 132, 0, 0, 0, 0, 0, 128, 131, 133, 136, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, 0, 0, 151, 0, 0, 0, 0, 0, 147, 150, 152, 155, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 157, 0, 0, 170, 0, 0, 0, 0, 0, 166, 169, 171, 174, 0, 175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 176, 0, 0, 189, 0, 0, 0, 0, 0, 185, 188, 190, 193, 0, 194, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195, 0, 0, 208, 0, 0, 0, 0, 0, 204, 207, 209, 212, 0, 213, 0, 0]
def jetTable : List Nat := [0, 1, 2, 0, 0, 3, 4, 0, 0, 0, 5, 0, 0, 0, 0, 6, 7, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 1 && y == 3 then 2 else if x == 2 && y == 1 then 3 else if x == 3 && y == 1 then 4 else 5

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 214 :=
  ⟨(collapsedBaseTable.getD (((ri * 3 + rj) * 3 + r) * 3 + dd) 0 - 1 + h) % 214, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 214 :=
  let base := groupBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0
  let off := jetTable.getD (((a.r * 3 + a.d) * 5 + pairIdx a.x a.y) * 5 + a.t) 0
  ⟨(base + off) % 214, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 214 × ℚ) :=
  specComb 23 3 5 1 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 23 3 1 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 23 3 5 1 1 1 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 23 3 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 23 3 1 1 1 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
  intro c
  have hmem : cols c ∈ colsList := by
    unfold cols
    rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact c.isLt)]
    exact List.getElem_mem _
  have h := List.all_eq_true.mp colParities_ok (cols c) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private theorem repSpecs_valid :
    repSpecsList.all (fun rs => decide (rs.i < 23 ∧ rs.j < 3 ∧ rs.x < 1009)) = true := by decide +kernel
private theorem cols_valid :
    colsList.all (fun c => decide (c.u < 65536 ∧ c.v < 65536)) = true := by decide +kernel

def rowScaleVec (r : Fin 214) : ZMod 1009 := rowScaleSpec 23 3 5 (repSpec r)
theorem rowScaleVec_ne (r : Fin 214) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 214) (j : Fin 218) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 5
        (intMod1009 (labelZ 23 (repSpec r).i)) (intMod1009 (labelZ 3 (repSpec r).j))
        (tagModNat 23 (repSpec r).i) (tagModNat 3 (repSpec r).j)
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

def pivL : List Nat := [0, 26, 43, 75, 118, 212, 213, 214, 211, 200, 201, 207, 199, 202, 203, 205, 187, 188, 189, 190, 191, 192, 193, 194, 186, 177, 180, 156, 157, 158, 165, 159, 160, 161, 162, 163, 164, 155, 90, 131, 166, 167, 119, 134, 120, 128, 122, 123, 124, 130, 125, 126, 127, 121, 129, 132, 133, 83, 76, 91, 77, 92, 78, 93, 79, 94, 80, 89, 86, 81, 82, 84, 85, 87, 88, 95, 114, 66, 109, 69, 70, 72, 111, 38, 73, 45, 71, 28, 49, 67, 32, 48, 115, 31, 34, 110, 35, 42, 44, 50, 112, 30, 46, 39, 37, 36, 40, 41, 113, 116, 117, 74, 20, 25, 24, 17, 18, 19, 21, 22, 23, 150, 146, 208, 148, 183, 147, 151, 182, 149, 27, 29, 33, 47, 16, 11, 14, 152, 101, 154, 53, 63, 142, 54, 139, 96, 102, 106, 51, 181, 153, 56, 108, 144, 170, 68, 141, 107, 168, 178, 5, 55, 198, 137, 59, 103, 65, 184, 176, 197, 1, 100, 138, 173, 52, 97, 64, 12, 185, 179, 209, 174, 172, 169, 104, 2, 195, 98, 61, 62, 3, 136, 4, 175, 8, 105, 196, 99, 58, 145, 9, 10, 13, 171, 204, 15, 206, 135, 143, 140, 60, 57, 6, 7]
theorem pivL_len : pivL.length = 214 := by decide +kernel
def freeL : List Nat := [210, 215, 216, 217]
def invPivL : List Nat := [0, 170, 185, 190, 192, 160, 212, 213, 194, 200, 201, 135, 177, 202, 136, 205, 134, 115, 116, 117, 112, 118, 119, 120, 114, 113, 1, 130, 87, 131, 101, 93, 90, 132, 94, 96, 105, 104, 83, 103, 106, 107, 97, 2, 98, 85, 102, 133, 91, 88, 99, 148, 174, 140, 143, 161, 151, 211, 198, 164, 210, 188, 189, 141, 176, 166, 77, 89, 155, 79, 80, 86, 81, 84, 111, 3, 58, 60, 62, 64, 66, 69, 70, 57, 71, 72, 68, 73, 74, 67, 38, 59, 61, 63, 65, 75, 145, 175, 187, 197, 171, 138, 146, 165, 184, 195, 147, 157, 152, 78, 95, 82, 100, 108, 76, 92, 109, 110, 4, 42, 44, 53, 46, 47, 48, 50, 51, 52, 45, 54, 49, 39, 55, 56, 43, 207, 191, 163, 172, 144, 209, 156, 142, 208, 153, 199, 122, 126, 124, 129, 121, 127, 137, 150, 139, 37, 27, 28, 29, 31, 32, 33, 34, 35, 36, 30, 40, 41, 158, 183, 154, 203, 182, 173, 181, 193, 168, 25, 159, 179, 26, 149, 128, 125, 167, 178, 24, 16, 17, 18, 19, 20, 21, 22, 23, 186, 196, 169, 162, 12, 9, 10, 13, 14, 204, 15, 206, 11, 123, 180, 214, 8, 5, 6, 7, 215, 216, 217]
theorem pivotMap_ok : checkPivotMap 218 214 4 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 214 ⊕ Fin 4 ≃ Fin 218 := pivotEquivOfLists 218 214 4 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0, 3, 4, 1, 2, 13, 32, 51, 70, 89, 108, 127, 146, 165, 184, 203, 31, 50, 69, 88, 107, 126, 145, 12, 164, 183, 202, 30, 49, 68, 87, 106, 125, 11, 144, 201, 163, 182, 17, 55, 74, 112, 48, 29, 67, 86, 105, 124, 10, 143, 162, 181, 200, 93, 20, 131, 36, 66, 104, 150, 161, 169, 85, 188, 9, 207, 123, 47, 142, 28, 180, 199, 77, 96, 58, 72, 172, 115, 39, 134, 153, 191, 210, 154, 152, 40, 38, 110, 59, 57, 91, 173, 171, 53, 97, 95, 103, 46, 84, 192, 190, 27, 116, 122, 135, 8, 21, 78, 114, 133, 19, 76, 141, 160, 179, 198, 61, 156, 42, 211, 137, 209, 23, 80, 175, 194, 118, 99, 65, 213, 34, 15, 148, 129, 167, 186, 205, 120, 158, 139, 6, 101, 82, 44, 177, 25, 63, 196, 83, 41, 64, 79, 62, 56, 149, 117, 157, 159, 90, 166, 197, 60, 170, 132, 16, 14, 18, 151, 92, 102, 22, 111, 24, 138, 5, 155, 168, 130, 178, 176, 94, 7, 37, 45, 174, 185, 98, 187, 73, 189, 100, 193, 33, 81, 140, 195, 147, 113, 75, 71, 52, 35, 26, 54, 204, 136, 206, 128, 208, 121, 43, 119, 212, 109]
def invRpermL : List Nat := [0, 3, 4, 1, 2, 174, 140, 181, 105, 64, 48, 33, 23, 5, 165, 131, 164, 38, 166, 110, 54, 106, 170, 122, 172, 145, 202, 101, 69, 43, 27, 16, 6, 192, 130, 201, 56, 182, 86, 78, 85, 149, 118, 210, 143, 183, 97, 67, 42, 28, 17, 7, 200, 93, 203, 39, 153, 89, 74, 88, 161, 116, 152, 146, 150, 128, 57, 44, 29, 18, 8, 199, 75, 188, 40, 198, 111, 72, 107, 151, 123, 193, 142, 148, 98, 62, 45, 30, 19, 9, 158, 90, 168, 53, 180, 95, 73, 94, 186, 127, 190, 141, 169, 96, 58, 46, 31, 20, 10, 213, 87, 171, 41, 197, 108, 77, 102, 155, 126, 211, 137, 209, 103, 66, 47, 32, 21, 11, 207, 133, 177, 55, 163, 109, 79, 104, 205, 120, 173, 139, 194, 112, 68, 49, 34, 22, 12, 196, 132, 154, 59, 167, 84, 80, 83, 175, 117, 156, 138, 157, 113, 60, 50, 36, 24, 13, 159, 134, 176, 61, 162, 92, 76, 91, 184, 124, 179, 144, 178, 114, 70, 51, 37, 25, 14, 185, 135, 187, 63, 189, 100, 81, 99, 191, 125, 195, 147, 160, 115, 71, 52, 35, 26, 15, 204, 136, 206, 65, 208, 121, 82, 119, 212, 129]
theorem rpermMap_ok : checkPermMap 214 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 214) := permOfLists 214 rpermL invRpermL rpermMap_ok



def topNat : List Nat := [25, 42, 50, 74, 89, 95, 117, 130, 134, 154, 165, 167, 185, 194, 210, 217]
private theorem topCheck_ok : checkTopListN 23 3 9 (60) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 23 3 9 (60) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 218 := by
  have := (checkTopListN_sound 23 3 9 (60) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 218) :
    columnWeight 23 3 9 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (60) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 23 3 9 (60) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 23 3 9 (60) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-9) (5) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 218) :=
  topIndices Finset.univ 23 3 9 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (60)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 218)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha





end
end Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M

#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK23L3D9.Sys0_M.top_ok
