module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard15InvChecks2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem invRowCheck75 : checkCols 1009 75 (invRows.getD 75 []) 0 bCols = true := by decide +kernel
theorem invRowCheck76 : checkCols 1009 76 (invRows.getD 76 []) 0 bCols = true := by decide +kernel
theorem invRowCheck77 : checkCols 1009 77 (invRows.getD 77 []) 0 bCols = true := by decide +kernel
theorem invRowCheck78 : checkCols 1009 78 (invRows.getD 78 []) 0 bCols = true := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK17L3D7
