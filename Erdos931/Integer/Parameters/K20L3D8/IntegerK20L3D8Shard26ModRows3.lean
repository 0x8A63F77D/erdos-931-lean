module
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8Shard25ModRows2

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK20L3D8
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
theorem uRow79_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨79, by decide⟩ = uRowsMod.getD 79 [] := by decide +kernel
theorem uRow80_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨80, by decide⟩ = uRowsMod.getD 80 [] := by decide +kernel
theorem uRow81_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨81, by decide⟩ = uRowsMod.getD 81 [] := by decide +kernel
theorem uRow82_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨82, by decide⟩ = uRowsMod.getD 82 [] := by decide +kernel
theorem uRow83_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨83, by decide⟩ = uRowsMod.getD 83 [] := by decide +kernel
theorem uRow84_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨84, by decide⟩ = uRowsMod.getD 84 [] := by decide +kernel
theorem uRow85_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨85, by decide⟩ = uRowsMod.getD 85 [] := by decide +kernel
theorem uRow86_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨86, by decide⟩ = uRowsMod.getD 86 [] := by decide +kernel
theorem uRow87_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨87, by decide⟩ = uRowsMod.getD 87 [] := by decide +kernel
theorem uRow88_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨88, by decide⟩ = uRowsMod.getD 88 [] := by decide +kernel
theorem uRow89_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨89, by decide⟩ = uRowsMod.getD 89 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK20L3D8
