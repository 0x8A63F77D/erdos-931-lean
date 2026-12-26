module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard19PivotCols2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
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
end
end Conjectures.Erdos.P931.IntegerK17L3D7
