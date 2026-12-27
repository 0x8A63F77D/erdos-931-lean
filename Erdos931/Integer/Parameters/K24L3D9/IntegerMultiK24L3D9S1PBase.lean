module
public import Erdos931.Integer.IntegerMultiChecks

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsList : List (Col 5) :=
  [
  ⟨0,1,0,by decide⟩,
  ⟨2,1,0,by decide⟩,
  ⟨4,1,0,by decide⟩,
  ⟨6,1,0,by decide⟩,
  ⟨8,1,0,by decide⟩,
  ⟨10,1,0,by decide⟩,
  ⟨12,1,0,by decide⟩,
  ⟨14,1,0,by decide⟩,
  ⟨16,1,0,by decide⟩,
  ⟨18,1,0,by decide⟩,
  ⟨20,1,0,by decide⟩,
  ⟨22,1,0,by decide⟩,
  ⟨24,1,0,by decide⟩,
  ⟨26,1,0,by decide⟩,
  ⟨28,1,0,by decide⟩,
  ⟨30,1,0,by decide⟩,
  ⟨32,1,0,by decide⟩,
  ⟨34,1,0,by decide⟩,
  ⟨36,1,0,by decide⟩,
  ⟨38,1,0,by decide⟩,
  ⟨40,1,0,by decide⟩,
  ⟨42,1,0,by decide⟩,
  ⟨44,1,0,by decide⟩,
  ⟨46,1,0,by decide⟩,
  ⟨48,1,0,by decide⟩,
  ⟨50,1,0,by decide⟩,
  ⟨52,1,0,by decide⟩,
  ⟨54,1,0,by decide⟩,
  ⟨0,3,0,by decide⟩,
  ⟨2,3,0,by decide⟩,
  ⟨4,3,0,by decide⟩,
  ⟨6,3,0,by decide⟩,
  ⟨8,3,0,by decide⟩,
  ⟨10,3,0,by decide⟩,
  ⟨12,3,0,by decide⟩,
  ⟨14,3,0,by decide⟩,
  ⟨16,3,0,by decide⟩,
  ⟨18,3,0,by decide⟩,
  ⟨20,3,0,by decide⟩,
  ⟨22,3,0,by decide⟩,
  ⟨24,3,0,by decide⟩,
  ⟨26,3,0,by decide⟩,
  ⟨28,3,0,by decide⟩,
  ⟨30,3,0,by decide⟩,
  ⟨32,3,0,by decide⟩,
  ⟨34,3,0,by decide⟩,
  ⟨36,3,0,by decide⟩,
  ⟨0,5,0,by decide⟩,
  ⟨2,5,0,by decide⟩,
  ⟨4,5,0,by decide⟩,
  ⟨6,5,0,by decide⟩,
  ⟨8,5,0,by decide⟩,
  ⟨10,5,0,by decide⟩,
  ⟨12,5,0,by decide⟩,
  ⟨14,5,0,by decide⟩,
  ⟨16,5,0,by decide⟩,
  ⟨18,5,0,by decide⟩,
  ⟨0,7,0,by decide⟩,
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
  ⟨49,1,1,by decide⟩,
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
  ⟨31,3,1,by decide⟩,
  ⟨1,5,1,by decide⟩,
  ⟨3,5,1,by decide⟩,
  ⟨5,5,1,by decide⟩,
  ⟨7,5,1,by decide⟩,
  ⟨9,5,1,by decide⟩,
  ⟨11,5,1,by decide⟩,
  ⟨13,5,1,by decide⟩,
  ⟨0,1,2,by decide⟩,
  ⟨2,1,2,by decide⟩,
  ⟨4,1,2,by decide⟩,
  ⟨6,1,2,by decide⟩,
  ⟨8,1,2,by decide⟩,
  ⟨10,1,2,by decide⟩,
  ⟨12,1,2,by decide⟩,
  ⟨14,1,2,by decide⟩,
  ⟨16,1,2,by decide⟩,
  ⟨18,1,2,by decide⟩,
  ⟨20,1,2,by decide⟩,
  ⟨22,1,2,by decide⟩,
  ⟨24,1,2,by decide⟩,
  ⟨26,1,2,by decide⟩,
  ⟨28,1,2,by decide⟩,
  ⟨30,1,2,by decide⟩,
  ⟨32,1,2,by decide⟩,
  ⟨34,1,2,by decide⟩,
  ⟨36,1,2,by decide⟩,
  ⟨38,1,2,by decide⟩,
  ⟨40,1,2,by decide⟩,
  ⟨42,1,2,by decide⟩,
  ⟨44,1,2,by decide⟩,
  ⟨0,3,2,by decide⟩,
  ⟨2,3,2,by decide⟩,
  ⟨4,3,2,by decide⟩,
  ⟨6,3,2,by decide⟩,
  ⟨8,3,2,by decide⟩,
  ⟨10,3,2,by decide⟩,
  ⟨12,3,2,by decide⟩,
  ⟨14,3,2,by decide⟩,
  ⟨16,3,2,by decide⟩,
  ⟨18,3,2,by decide⟩,
  ⟨20,3,2,by decide⟩,
  ⟨22,3,2,by decide⟩,
  ⟨24,3,2,by decide⟩,
  ⟨26,3,2,by decide⟩,
  ⟨0,5,2,by decide⟩,
  ⟨2,5,2,by decide⟩,
  ⟨4,5,2,by decide⟩,
  ⟨6,5,2,by decide⟩,
  ⟨8,5,2,by decide⟩,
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
  ⟨0,1,4,by decide⟩,
  ⟨2,1,4,by decide⟩,
  ⟨4,1,4,by decide⟩,
  ⟨6,1,4,by decide⟩,
  ⟨8,1,4,by decide⟩,
  ⟨10,1,4,by decide⟩,
  ⟨12,1,4,by decide⟩,
  ⟨14,1,4,by decide⟩,
  ⟨16,1,4,by decide⟩,
  ⟨18,1,4,by decide⟩,
  ⟨20,1,4,by decide⟩,
  ⟨22,1,4,by decide⟩,
  ⟨24,1,4,by decide⟩,
  ⟨26,1,4,by decide⟩,
  ⟨28,1,4,by decide⟩,
  ⟨30,1,4,by decide⟩,
  ⟨32,1,4,by decide⟩,
  ⟨34,1,4,by decide⟩,
  ⟨0,3,4,by decide⟩,
  ⟨2,3,4,by decide⟩,
  ⟨4,3,4,by decide⟩,
  ⟨6,3,4,by decide⟩,
  ⟨8,3,4,by decide⟩,
  ⟨10,3,4,by decide⟩,
  ⟨12,3,4,by decide⟩,
  ⟨14,3,4,by decide⟩,
  ⟨16,3,4,by decide⟩,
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
  ⟨1,3,5,by decide⟩,
  ⟨3,3,5,by decide⟩,
  ⟨5,3,5,by decide⟩,
  ⟨7,3,5,by decide⟩,
  ⟨9,3,5,by decide⟩,
  ⟨11,3,5,by decide⟩
]
theorem colsList_len : colsList.length = 229 := by decide +kernel
def cols (i : Fin 229) : Col 5 := colsList.getD i.val ⟨0, 0, 0, by decide⟩

def repSpecsList : List RowSpec :=
  [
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
  ⟨22,2,2,0,0,1,1⟩,
  ⟨23,1,0,1,0,1,1⟩,
  ⟨23,1,0,1,1,1,1⟩,
  ⟨23,1,0,1,0,2,1⟩,
  ⟨23,2,0,0,0,0,0⟩,
  ⟨23,2,0,0,1,0,0⟩,
  ⟨23,2,0,0,2,0,0⟩,
  ⟨23,2,0,0,3,0,0⟩,
  ⟨23,2,0,0,4,0,0⟩,
  ⟨23,2,0,0,5,0,0⟩,
  ⟨23,2,0,1,0,1,1⟩,
  ⟨23,2,0,1,1,1,1⟩,
  ⟨23,2,0,1,0,2,1⟩,
  ⟨23,2,0,2,0,1,1⟩,
  ⟨23,1,1,1,0,1,1⟩,
  ⟨23,2,1,0,0,1,1⟩,
  ⟨23,2,1,0,1,1,1⟩,
  ⟨23,2,1,0,0,1,2⟩,
  ⟨23,2,1,1,0,1,1⟩,
  ⟨23,2,2,0,0,1,1⟩
]
theorem repSpecsList_len : repSpecsList.length = 228 := by decide +kernel
def repSpec (r : Fin 228) : RowSpec := repSpecsList.getD r.val ⟨0,0,0,0,0,0,0⟩

def rowMatrix : Matrix (Fin 228) (Fin 229) ℤ :=
  fun r j => specEntry 24 3 5 (repSpec r) (cols j)

def refI (i : ℕ) : ℕ := if 2 * i + 1 ≥ 24 then i else 24 - 1 - i
def refJ (j : ℕ) : ℕ := if 2 * j + 1 ≥ 3 then j else 3 - 1 - j
def collapsedBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 175, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 213, 0, 0, 0, 0, 0, 0, 0, 0]
def groupBaseTable : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 9, 12, 14, 17, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 32, 0, 0, 0, 0, 0, 28, 31, 33, 36, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 51, 0, 0, 0, 0, 0, 47, 50, 52, 55, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 0, 0, 70, 0, 0, 0, 0, 0, 66, 69, 71, 74, 0, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 89, 0, 0, 0, 0, 0, 85, 88, 90, 93, 0, 94, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 0, 0, 108, 0, 0, 0, 0, 0, 104, 107, 109, 112, 0, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114, 0, 0, 127, 0, 0, 0, 0, 0, 123, 126, 128, 131, 0, 132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133, 0, 0, 146, 0, 0, 0, 0, 0, 142, 145, 147, 150, 0, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 165, 0, 0, 0, 0, 0, 161, 164, 166, 169, 0, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171, 0, 0, 184, 0, 0, 0, 0, 0, 180, 183, 185, 188, 0, 189, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 190, 0, 0, 203, 0, 0, 0, 0, 0, 199, 202, 204, 207, 0, 208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 209, 0, 0, 222, 0, 0, 0, 0, 0, 218, 221, 223, 226, 0, 227, 0, 0]
def jetTable : List Nat := [0, 1, 2, 0, 0, 3, 4, 0, 0, 0, 5, 0, 0, 0, 0, 6, 7, 0, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairIdx : ℕ → ℕ → ℕ := fun x y => if x == 1 && y == 1 then 0 else if x == 1 && y == 2 then 1 else if x == 1 && y == 3 then 2 else if x == 2 && y == 1 then 3 else if x == 3 && y == 1 then 4 else 5

def isCollapsed (a : Need) : Bool :=
  collapsedBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0 != 0
def colIdx (ri rj r dd h : ℕ) : Fin 228 :=
  ⟨(collapsedBaseTable.getD (((ri * 3 + rj) * 3 + r) * 3 + dd) 0 - 1 + h) % 228, Nat.mod_lt _ (by decide)⟩
def entryIdx (a : Need) : Fin 228 :=
  let base := groupBaseTable.getD (((a.i * 3 + a.j) * 3 + a.r) * 3 + a.d) 0
  let off := jetTable.getD (((a.r * 3 + a.d) * 5 + pairIdx a.x a.y) * 5 + a.t) 0
  ⟨(base + off) % 228, Nat.mod_lt _ (by decide)⟩
def comb : Need → List (Fin 228 × ℚ) :=
  specComb 24 3 5 0 1 refI refJ isCollapsed entryIdx colIdx

private theorem colParities_ok : checkColParitiesN 24 3 0 1 colsList = true := by decide +kernel
private theorem specCover_ok : checkSpecCover 24 3 5 1 1 0 1 repSpec refI refJ isCollapsed entryIdx colIdx = true := by decide +kernel

theorem exactCover_ok : homogeneousCoverCheck 24 3 1 1 cols rowMatrix comb = true := by
  apply homogeneousCoverCheck_of_spec 24 3 1 1 0 1 cols repSpec refI refJ isCollapsed entryIdx colIdx ?_ specCover_ok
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

def rowScaleVec (r : Fin 228) : ZMod 1009 := rowScaleSpec 24 3 5 (repSpec r)
theorem rowScaleVec_ne (r : Fin 228) : rowScaleVec r ≠ 0 := by
  have hmem : repSpec r ∈ repSpecsList := by
    unfold repSpec
    rw [List.getD_eq_getElem _ _ (by rw [repSpecsList_len]; exact r.isLt)]
    exact List.getElem_mem _
  have hv := of_decide_eq_true (List.all_eq_true.mp repSpecs_valid _ hmem)
  exact rowScaleSpec_ne_zero (repSpec r) hv.1 hv.2.1 hv.2.2 (by decide) (by decide)

theorem scaled_sound (r : Fin 228) (j : Fin 229) :
    (rowMatrix r j : ZMod 1009) =
      rowScaleVec r * (scaledEntrySpecNat 5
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

def pivL : List Nat := [199, 223, 224, 225, 226, 227, 216, 213, 221, 217, 214, 219, 215, 129, 28, 200, 201, 202, 203, 206, 204, 205, 207, 190, 191, 198, 168, 169, 170, 171, 172, 173, 174, 175, 176, 178, 177, 159, 130, 131, 132, 133, 136, 134, 135, 138, 137, 139, 140, 141, 142, 57, 47, 0, 54, 55, 56, 51, 52, 48, 49, 50, 53, 38, 39, 40, 41, 87, 143, 106, 86, 96, 83, 84, 85, 88, 93, 90, 89, 98, 91, 92, 94, 95, 97, 43, 44, 42, 46, 45, 122, 120, 24, 26, 27, 23, 25, 20, 21, 19, 22, 121, 128, 78, 162, 80, 77, 123, 192, 124, 126, 163, 127, 75, 82, 165, 194, 218, 197, 125, 74, 222, 193, 160, 196, 181, 102, 101, 105, 103, 100, 179, 145, 144, 146, 147, 104, 180, 110, 107, 108, 109, 37, 99, 9, 29, 1, 30, 35, 31, 34, 32, 33, 36, 7, 6, 8, 2, 3, 4, 5, 11, 14, 15, 16, 17, 18, 10, 12, 13, 149, 65, 154, 152, 151, 189, 118, 61, 114, 195, 184, 182, 71, 113, 115, 59, 187, 156, 208, 62, 72, 155, 117, 186, 68, 153, 150, 167, 119, 67, 209, 60, 183, 185, 210, 79, 63, 116, 188, 76, 73, 211, 212, 70, 164, 111, 81, 66, 166, 161, 220, 69, 112, 148, 157, 158, 64, 58]
theorem pivL_len : pivL.length = 228 := by decide +kernel
def freeL : List Nat := [228]
def invPivL : List Nat := [53, 146, 157, 158, 159, 160, 155, 154, 156, 144, 167, 161, 168, 169, 162, 163, 164, 165, 166, 99, 97, 98, 100, 95, 92, 96, 93, 94, 14, 145, 147, 149, 151, 152, 150, 148, 153, 142, 63, 64, 65, 66, 87, 85, 86, 89, 88, 52, 59, 60, 61, 57, 58, 62, 54, 55, 56, 51, 227, 185, 201, 177, 189, 206, 226, 171, 217, 199, 194, 221, 213, 182, 190, 210, 120, 113, 209, 106, 103, 205, 105, 216, 114, 72, 73, 74, 70, 67, 75, 78, 77, 80, 81, 76, 82, 83, 71, 84, 79, 143, 130, 127, 126, 129, 136, 128, 69, 139, 140, 141, 138, 215, 222, 183, 178, 184, 207, 192, 176, 198, 91, 101, 90, 107, 109, 119, 110, 112, 102, 13, 38, 39, 40, 41, 43, 44, 42, 46, 45, 47, 48, 49, 50, 68, 133, 132, 134, 135, 223, 170, 196, 174, 173, 195, 172, 191, 187, 224, 225, 37, 123, 219, 104, 111, 214, 115, 218, 197, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 35, 131, 137, 125, 181, 202, 180, 203, 193, 186, 208, 175, 23, 24, 108, 122, 116, 179, 124, 118, 25, 0, 15, 16, 17, 18, 20, 21, 19, 22, 188, 200, 204, 211, 212, 7, 10, 12, 6, 9, 117, 11, 220, 8, 121, 1, 2, 3, 4, 5, 228]
theorem pivotMap_ok : checkPivotMap 229 228 1 pivL freeL invPivL = true := by decide +kernel
def pivot : Fin 228 ⊕ Fin 1 ≃ Fin 229 := pivotEquivOfLists 229 228 1 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [7, 8, 27, 46, 65, 84, 217, 103, 122, 141, 160, 179, 198, 24, 22, 26, 45, 64, 83, 216, 102, 121, 140, 159, 178, 197, 44, 101, 63, 82, 120, 139, 215, 158, 177, 196, 25, 6, 43, 62, 81, 5, 214, 100, 119, 138, 157, 176, 195, 53, 148, 31, 28, 95, 60, 79, 174, 41, 98, 117, 136, 155, 3, 193, 212, 54, 149, 80, 86, 96, 99, 118, 4, 61, 137, 156, 23, 175, 194, 213, 42, 147, 52, 91, 224, 225, 92, 189, 56, 206, 90, 223, 94, 109, 71, 113, 37, 128, 132, 16, 151, 33, 110, 111, 15, 35, 168, 170, 129, 187, 130, 75, 72, 14, 73, 166, 167, 34, 185, 186, 204, 227, 205, 208, 18, 97, 143, 162, 10, 200, 181, 29, 48, 30, 67, 105, 219, 124, 39, 153, 172, 210, 106, 104, 40, 123, 152, 11, 66, 150, 169, 85, 161, 17, 171, 209, 12, 127, 2, 108, 146, 70, 88, 165, 59, 116, 218, 202, 222, 144, 38, 154, 173, 211, 188, 199, 78, 13, 183, 36, 125, 164, 47, 20, 184, 68, 131, 93, 77, 87, 190, 0, 192, 126, 145, 50, 135, 163, 191, 180, 76, 1, 58, 203, 133, 201, 89, 207, 182, 114, 9, 49, 51, 55, 134, 32, 19, 69, 115, 112, 220, 221, 142, 74, 57, 107, 226, 21]
def invRpermL : List Nat := [191, 201, 158, 62, 72, 41, 37, 0, 1, 210, 128, 147, 156, 177, 113, 104, 99, 153, 124, 216, 183, 227, 14, 76, 13, 36, 15, 2, 52, 131, 133, 51, 215, 101, 117, 105, 179, 96, 170, 138, 144, 57, 80, 38, 26, 16, 3, 182, 132, 211, 195, 212, 82, 49, 65, 213, 88, 224, 202, 164, 54, 73, 39, 28, 17, 4, 148, 134, 185, 217, 161, 94, 112, 114, 223, 111, 200, 188, 176, 55, 67, 40, 29, 18, 5, 151, 68, 189, 162, 206, 90, 83, 86, 187, 92, 53, 69, 125, 58, 70, 43, 27, 20, 7, 143, 135, 142, 225, 159, 93, 102, 103, 219, 95, 209, 218, 165, 59, 71, 44, 30, 21, 8, 145, 137, 180, 193, 157, 97, 108, 110, 186, 98, 204, 214, 196, 60, 74, 45, 31, 22, 9, 222, 126, 169, 194, 160, 81, 50, 66, 149, 100, 146, 139, 171, 61, 75, 46, 33, 23, 10, 152, 127, 197, 181, 163, 115, 116, 106, 150, 107, 154, 140, 172, 56, 77, 47, 34, 24, 11, 199, 130, 208, 178, 184, 118, 119, 109, 174, 87, 190, 198, 192, 63, 78, 48, 35, 25, 12, 175, 129, 205, 167, 203, 120, 122, 89, 207, 123, 155, 141, 173, 64, 79, 42, 32, 19, 6, 166, 136, 220, 221, 168, 91, 84, 85, 226, 121]
theorem rpermMap_ok : checkPermMap 228 rpermL invRpermL = true := by decide +kernel
def rperm : Equiv.Perm (Fin 228) := permOfLists 228 rpermL invRpermL rpermMap_ok



def topNat : List Nat := [27, 46, 56, 57, 82, 98, 105, 128, 142, 147, 167, 178, 180, 198, 207, 222, 228]
private theorem topCheck_ok : checkTopListN 24 3 9 (63) colsList 0 topNat = true := by decide +kernel
theorem topNat_nodup : topNat.Nodup := (checkTopListN_sound 24 3 9 (63) colsList 0 topNat topCheck_ok).1
theorem topNat_lt (i : Nat) (hi : i ∈ topNat) : i < 229 := by
  have := (checkTopListN_sound 24 3 9 (63) colsList 0 topNat topCheck_ok).2.1 i hi
  rw [colsList_len] at this; omega
private theorem topNat_iff (j : Nat) (hj : j < 229) :
    columnWeight 24 3 9 (colsList.getD j ⟨0, 0, 0, by decide⟩).u
      (colsList.getD j ⟨0, 0, 0, by decide⟩).v
      (colsList.getD j ⟨0, 0, 0, by decide⟩).s = (63) ↔ j ∈ topNat := by
  have h := (checkTopListN_sound 24 3 9 (63) colsList 0 topNat topCheck_ok).2.2 j (by rw [colsList_len]; exact hj)
  simpa only [zero_add] using h
theorem weightLe_ok : checkWeightLeN 24 3 9 (63) colsList = true := by decide +kernel
theorem expBounds_ok : checkExpBoundsN 3 (-9) (7) colsList topNat = true := by decide +kernel

def topColumns : Finset (Fin 229) :=
  topIndices Finset.univ 24 3 9 (fun i => (cols i).u) (fun i => (cols i).v) (fun i => (cols i).s) (63)

theorem top_ok : topColumns = (topNat.pmap (fun i hi => (⟨i, hi⟩ : Fin 229)) topNat_lt).toFinset := by
  ext i
  simp only [topColumns, topIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_pmap]
  rw [show cols i = colsList.getD i.val ⟨0, 0, 0, by decide⟩ from rfl, topNat_iff i.val i.isLt]
  constructor
  · intro hm; exact ⟨i.val, hm, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ha





end
end Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P

#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.exactCover_ok
#print axioms Conjectures.Erdos.P931.IntegerMultiK24L3D9.Sys1_P.top_ok
