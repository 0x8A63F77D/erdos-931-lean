module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard09InvChecks1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem invRowCheck50 : checkCols 1009 50 (invRows.getD 50 []) 0 bCols = true := by decide +kernel
theorem invRowCheck51 : checkCols 1009 51 (invRows.getD 51 []) 0 bCols = true := by decide +kernel
theorem invRowCheck52 : checkCols 1009 52 (invRows.getD 52 []) 0 bCols = true := by decide +kernel
theorem invRowCheck53 : checkCols 1009 53 (invRows.getD 53 []) 0 bCols = true := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK12L3D5
