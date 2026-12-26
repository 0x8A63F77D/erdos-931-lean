module
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7Shard24ModRows2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK17L3D7
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem uRow75_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨75, by decide⟩ = uRowsMod.getD 75 [] := by decide +kernel
theorem uRow76_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨76, by decide⟩ = uRowsMod.getD 76 [] := by decide +kernel
theorem uRow77_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨77, by decide⟩ = uRowsMod.getD 77 [] := by decide +kernel
theorem uRow78_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨78, by decide⟩ = uRowsMod.getD 78 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK17L3D7
