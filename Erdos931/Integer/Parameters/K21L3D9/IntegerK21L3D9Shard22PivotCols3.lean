module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard21PivotCols2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem bCol75_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨75, by decide⟩ = bCols.getD 75 [] := by decide +kernel
theorem bCol76_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨76, by decide⟩ = bCols.getD 76 [] := by decide +kernel
theorem bCol77_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨77, by decide⟩ = bCols.getD 77 [] := by decide +kernel
theorem bCol78_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨78, by decide⟩ = bCols.getD 78 [] := by decide +kernel
theorem bCol79_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨79, by decide⟩ = bCols.getD 79 [] := by decide +kernel
theorem bCol80_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨80, by decide⟩ = bCols.getD 80 [] := by decide +kernel
theorem bCol81_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨81, by decide⟩ = bCols.getD 81 [] := by decide +kernel
theorem bCol82_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨82, by decide⟩ = bCols.getD 82 [] := by decide +kernel
theorem bCol83_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨83, by decide⟩ = bCols.getD 83 [] := by decide +kernel
theorem bCol84_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨84, by decide⟩ = bCols.getD 84 [] := by decide +kernel
theorem bCol85_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨85, by decide⟩ = bCols.getD 85 [] := by decide +kernel
theorem bCol86_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨86, by decide⟩ = bCols.getD 86 [] := by decide +kernel
theorem bCol87_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨87, by decide⟩ = bCols.getD 87 [] := by decide +kernel
theorem bCol88_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨88, by decide⟩ = bCols.getD 88 [] := by decide +kernel
theorem bCol89_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨89, by decide⟩ = bCols.getD 89 [] := by decide +kernel
theorem bCol90_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨90, by decide⟩ = bCols.getD 90 [] := by decide +kernel
theorem bCol91_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨91, by decide⟩ = bCols.getD 91 [] := by decide +kernel
theorem bCol92_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨92, by decide⟩ = bCols.getD 92 [] := by decide +kernel
theorem bCol93_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨93, by decide⟩ = bCols.getD 93 [] := by decide +kernel
theorem bCol94_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨94, by decide⟩ = bCols.getD 94 [] := by decide +kernel
theorem bCol95_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨95, by decide⟩ = bCols.getD 95 [] := by decide +kernel
theorem bCol96_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨96, by decide⟩ = bCols.getD 96 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK21L3D9
