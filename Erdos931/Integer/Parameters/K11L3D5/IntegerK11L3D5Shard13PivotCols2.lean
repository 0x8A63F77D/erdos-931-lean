module
public import Erdos931.Integer.Parameters.K11L3D5.IntegerK11L3D5Shard12PivotCols1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem bCol50_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨50, by decide⟩ = bCols.getD 50 [] := by decide +kernel
theorem bCol51_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨51, by decide⟩ = bCols.getD 51 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK11L3D5
