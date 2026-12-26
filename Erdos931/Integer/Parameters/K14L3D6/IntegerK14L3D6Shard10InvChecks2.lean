module
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6Shard09InvChecks1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK14L3D6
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
theorem invRowCheck54 : checkCols 1009 54 (invRows.getD 54 []) 0 bCols = true := by decide +kernel
theorem invRowCheck55 : checkCols 1009 55 (invRows.getD 55 []) 0 bCols = true := by decide +kernel
theorem invRowCheck56 : checkCols 1009 56 (invRows.getD 56 []) 0 bCols = true := by decide +kernel
theorem invRowCheck57 : checkCols 1009 57 (invRows.getD 57 []) 0 bCols = true := by decide +kernel
theorem invRowCheck58 : checkCols 1009 58 (invRows.getD 58 []) 0 bCols = true := by decide +kernel
theorem invRowCheck59 : checkCols 1009 59 (invRows.getD 59 []) 0 bCols = true := by decide +kernel
theorem invRowCheck60 : checkCols 1009 60 (invRows.getD 60 []) 0 bCols = true := by decide +kernel
theorem invRowCheck61 : checkCols 1009 61 (invRows.getD 61 []) 0 bCols = true := by decide +kernel
theorem invRowCheck62 : checkCols 1009 62 (invRows.getD 62 []) 0 bCols = true := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK14L3D6
