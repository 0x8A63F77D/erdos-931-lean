module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard07PivotData

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem invRowCheck0 : checkCols 1009 0 (invRows.getD 0 []) 0 bCols = true := by decide +kernel
theorem invRowCheck1 : checkCols 1009 1 (invRows.getD 1 []) 0 bCols = true := by decide +kernel
theorem invRowCheck2 : checkCols 1009 2 (invRows.getD 2 []) 0 bCols = true := by decide +kernel
theorem invRowCheck3 : checkCols 1009 3 (invRows.getD 3 []) 0 bCols = true := by decide +kernel
theorem invRowCheck4 : checkCols 1009 4 (invRows.getD 4 []) 0 bCols = true := by decide +kernel
theorem invRowCheck5 : checkCols 1009 5 (invRows.getD 5 []) 0 bCols = true := by decide +kernel
theorem invRowCheck6 : checkCols 1009 6 (invRows.getD 6 []) 0 bCols = true := by decide +kernel
theorem invRowCheck7 : checkCols 1009 7 (invRows.getD 7 []) 0 bCols = true := by decide +kernel
theorem invRowCheck8 : checkCols 1009 8 (invRows.getD 8 []) 0 bCols = true := by decide +kernel
theorem invRowCheck9 : checkCols 1009 9 (invRows.getD 9 []) 0 bCols = true := by decide +kernel
theorem invRowCheck10 : checkCols 1009 10 (invRows.getD 10 []) 0 bCols = true := by decide +kernel
theorem invRowCheck11 : checkCols 1009 11 (invRows.getD 11 []) 0 bCols = true := by decide +kernel
theorem invRowCheck12 : checkCols 1009 12 (invRows.getD 12 []) 0 bCols = true := by decide +kernel
theorem invRowCheck13 : checkCols 1009 13 (invRows.getD 13 []) 0 bCols = true := by decide +kernel
theorem invRowCheck14 : checkCols 1009 14 (invRows.getD 14 []) 0 bCols = true := by decide +kernel
theorem invRowCheck15 : checkCols 1009 15 (invRows.getD 15 []) 0 bCols = true := by decide +kernel
theorem invRowCheck16 : checkCols 1009 16 (invRows.getD 16 []) 0 bCols = true := by decide +kernel
theorem invRowCheck17 : checkCols 1009 17 (invRows.getD 17 []) 0 bCols = true := by decide +kernel
theorem invRowCheck18 : checkCols 1009 18 (invRows.getD 18 []) 0 bCols = true := by decide +kernel
theorem invRowCheck19 : checkCols 1009 19 (invRows.getD 19 []) 0 bCols = true := by decide +kernel
theorem invRowCheck20 : checkCols 1009 20 (invRows.getD 20 []) 0 bCols = true := by decide +kernel
theorem invRowCheck21 : checkCols 1009 21 (invRows.getD 21 []) 0 bCols = true := by decide +kernel
theorem invRowCheck22 : checkCols 1009 22 (invRows.getD 22 []) 0 bCols = true := by decide +kernel
theorem invRowCheck23 : checkCols 1009 23 (invRows.getD 23 []) 0 bCols = true := by decide +kernel
theorem invRowCheck24 : checkCols 1009 24 (invRows.getD 24 []) 0 bCols = true := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK10L4D3
