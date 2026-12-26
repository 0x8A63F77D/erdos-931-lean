module
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6Shard16ModRows1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK14L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem uRow50_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨50, by decide⟩ = uRowsMod.getD 50 [] := by decide +kernel
theorem uRow51_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨51, by decide⟩ = uRowsMod.getD 51 [] := by decide +kernel
theorem uRow52_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨52, by decide⟩ = uRowsMod.getD 52 [] := by decide +kernel
theorem uRow53_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨53, by decide⟩ = uRowsMod.getD 53 [] := by decide +kernel
theorem uRow54_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨54, by decide⟩ = uRowsMod.getD 54 [] := by decide +kernel
theorem uRow55_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨55, by decide⟩ = uRowsMod.getD 55 [] := by decide +kernel
theorem uRow56_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨56, by decide⟩ = uRowsMod.getD 56 [] := by decide +kernel
theorem uRow57_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨57, by decide⟩ = uRowsMod.getD 57 [] := by decide +kernel
theorem uRow58_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨58, by decide⟩ = uRowsMod.getD 58 [] := by decide +kernel
theorem uRow59_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨59, by decide⟩ = uRowsMod.getD 59 [] := by decide +kernel
theorem uRow60_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨60, by decide⟩ = uRowsMod.getD 60 [] := by decide +kernel
theorem uRow61_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨61, by decide⟩ = uRowsMod.getD 61 [] := by decide +kernel
theorem uRow62_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨62, by decide⟩ = uRowsMod.getD 62 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK14L3D6
