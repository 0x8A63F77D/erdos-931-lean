module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard16InvChecks3

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem bCol0_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨0, by decide⟩ = bCols.getD 0 [] := by decide +kernel
theorem bCol1_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨1, by decide⟩ = bCols.getD 1 [] := by decide +kernel
theorem bCol2_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨2, by decide⟩ = bCols.getD 2 [] := by decide +kernel
theorem bCol3_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨3, by decide⟩ = bCols.getD 3 [] := by decide +kernel
theorem bCol4_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨4, by decide⟩ = bCols.getD 4 [] := by decide +kernel
theorem bCol5_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨5, by decide⟩ = bCols.getD 5 [] := by decide +kernel
theorem bCol6_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨6, by decide⟩ = bCols.getD 6 [] := by decide +kernel
theorem bCol7_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨7, by decide⟩ = bCols.getD 7 [] := by decide +kernel
theorem bCol8_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨8, by decide⟩ = bCols.getD 8 [] := by decide +kernel
theorem bCol9_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨9, by decide⟩ = bCols.getD 9 [] := by decide +kernel
theorem bCol10_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨10, by decide⟩ = bCols.getD 10 [] := by decide +kernel
theorem bCol11_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨11, by decide⟩ = bCols.getD 11 [] := by decide +kernel
theorem bCol12_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨12, by decide⟩ = bCols.getD 12 [] := by decide +kernel
theorem bCol13_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨13, by decide⟩ = bCols.getD 13 [] := by decide +kernel
theorem bCol14_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨14, by decide⟩ = bCols.getD 14 [] := by decide +kernel
theorem bCol15_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨15, by decide⟩ = bCols.getD 15 [] := by decide +kernel
theorem bCol16_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨16, by decide⟩ = bCols.getD 16 [] := by decide +kernel
theorem bCol17_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨17, by decide⟩ = bCols.getD 17 [] := by decide +kernel
theorem bCol18_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨18, by decide⟩ = bCols.getD 18 [] := by decide +kernel
theorem bCol19_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨19, by decide⟩ = bCols.getD 19 [] := by decide +kernel
theorem bCol20_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨20, by decide⟩ = bCols.getD 20 [] := by decide +kernel
theorem bCol21_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨21, by decide⟩ = bCols.getD 21 [] := by decide +kernel
theorem bCol22_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨22, by decide⟩ = bCols.getD 22 [] := by decide +kernel
theorem bCol23_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨23, by decide⟩ = bCols.getD 23 [] := by decide +kernel
theorem bCol24_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨24, by decide⟩ = bCols.getD 24 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK17L3D7
