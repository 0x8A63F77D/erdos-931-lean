module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard17InvChecks2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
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
theorem invRowCheck79 : checkCols 1009 79 (invRows.getD 79 []) 0 bCols = true := by decide +kernel
theorem invRowCheck80 : checkCols 1009 80 (invRows.getD 80 []) 0 bCols = true := by decide +kernel
theorem invRowCheck81 : checkCols 1009 81 (invRows.getD 81 []) 0 bCols = true := by decide +kernel
theorem invRowCheck82 : checkCols 1009 82 (invRows.getD 82 []) 0 bCols = true := by decide +kernel
theorem invRowCheck83 : checkCols 1009 83 (invRows.getD 83 []) 0 bCols = true := by decide +kernel
theorem invRowCheck84 : checkCols 1009 84 (invRows.getD 84 []) 0 bCols = true := by decide +kernel
theorem invRowCheck85 : checkCols 1009 85 (invRows.getD 85 []) 0 bCols = true := by decide +kernel
theorem invRowCheck86 : checkCols 1009 86 (invRows.getD 86 []) 0 bCols = true := by decide +kernel
theorem invRowCheck87 : checkCols 1009 87 (invRows.getD 87 []) 0 bCols = true := by decide +kernel
theorem invRowCheck88 : checkCols 1009 88 (invRows.getD 88 []) 0 bCols = true := by decide +kernel
theorem invRowCheck89 : checkCols 1009 89 (invRows.getD 89 []) 0 bCols = true := by decide +kernel
theorem invRowCheck90 : checkCols 1009 90 (invRows.getD 90 []) 0 bCols = true := by decide +kernel
theorem invRowCheck91 : checkCols 1009 91 (invRows.getD 91 []) 0 bCols = true := by decide +kernel
theorem invRowCheck92 : checkCols 1009 92 (invRows.getD 92 []) 0 bCols = true := by decide +kernel
theorem invRowCheck93 : checkCols 1009 93 (invRows.getD 93 []) 0 bCols = true := by decide +kernel
theorem invRowCheck94 : checkCols 1009 94 (invRows.getD 94 []) 0 bCols = true := by decide +kernel
theorem invRowCheck95 : checkCols 1009 95 (invRows.getD 95 []) 0 bCols = true := by decide +kernel
theorem invRowCheck96 : checkCols 1009 96 (invRows.getD 96 []) 0 bCols = true := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK21L3D9
