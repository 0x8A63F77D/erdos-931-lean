module
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6Shard14ModData

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem uRow0_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨0, by decide⟩ = uRowsMod.getD 0 [] := by decide +kernel
theorem uRow1_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨1, by decide⟩ = uRowsMod.getD 1 [] := by decide +kernel
theorem uRow2_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨2, by decide⟩ = uRowsMod.getD 2 [] := by decide +kernel
theorem uRow3_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨3, by decide⟩ = uRowsMod.getD 3 [] := by decide +kernel
theorem uRow4_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨4, by decide⟩ = uRowsMod.getD 4 [] := by decide +kernel
theorem uRow5_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨5, by decide⟩ = uRowsMod.getD 5 [] := by decide +kernel
theorem uRow6_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨6, by decide⟩ = uRowsMod.getD 6 [] := by decide +kernel
theorem uRow7_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨7, by decide⟩ = uRowsMod.getD 7 [] := by decide +kernel
theorem uRow8_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨8, by decide⟩ = uRowsMod.getD 8 [] := by decide +kernel
theorem uRow9_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨9, by decide⟩ = uRowsMod.getD 9 [] := by decide +kernel
theorem uRow10_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨10, by decide⟩ = uRowsMod.getD 10 [] := by decide +kernel
theorem uRow11_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨11, by decide⟩ = uRowsMod.getD 11 [] := by decide +kernel
theorem uRow12_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨12, by decide⟩ = uRowsMod.getD 12 [] := by decide +kernel
theorem uRow13_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨13, by decide⟩ = uRowsMod.getD 13 [] := by decide +kernel
theorem uRow14_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨14, by decide⟩ = uRowsMod.getD 14 [] := by decide +kernel
theorem uRow15_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨15, by decide⟩ = uRowsMod.getD 15 [] := by decide +kernel
theorem uRow16_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨16, by decide⟩ = uRowsMod.getD 16 [] := by decide +kernel
theorem uRow17_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨17, by decide⟩ = uRowsMod.getD 17 [] := by decide +kernel
theorem uRow18_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨18, by decide⟩ = uRowsMod.getD 18 [] := by decide +kernel
theorem uRow19_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨19, by decide⟩ = uRowsMod.getD 19 [] := by decide +kernel
theorem uRow20_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨20, by decide⟩ = uRowsMod.getD 20 [] := by decide +kernel
theorem uRow21_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨21, by decide⟩ = uRowsMod.getD 21 [] := by decide +kernel
theorem uRow22_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨22, by decide⟩ = uRowsMod.getD 22 [] := by decide +kernel
theorem uRow23_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨23, by decide⟩ = uRowsMod.getD 23 [] := by decide +kernel
theorem uRow24_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨24, by decide⟩ = uRowsMod.getD 24 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK15L3D6
