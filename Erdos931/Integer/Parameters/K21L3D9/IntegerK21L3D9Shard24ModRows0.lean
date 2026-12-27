module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard23ModData

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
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

theorem uRow25_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨25, by decide⟩ = uRowsMod.getD 25 [] := by decide +kernel
theorem uRow26_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨26, by decide⟩ = uRowsMod.getD 26 [] := by decide +kernel
theorem uRow27_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨27, by decide⟩ = uRowsMod.getD 27 [] := by decide +kernel
theorem uRow28_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨28, by decide⟩ = uRowsMod.getD 28 [] := by decide +kernel
theorem uRow29_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨29, by decide⟩ = uRowsMod.getD 29 [] := by decide +kernel
theorem uRow30_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨30, by decide⟩ = uRowsMod.getD 30 [] := by decide +kernel
theorem uRow31_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨31, by decide⟩ = uRowsMod.getD 31 [] := by decide +kernel
theorem uRow32_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨32, by decide⟩ = uRowsMod.getD 32 [] := by decide +kernel
theorem uRow33_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨33, by decide⟩ = uRowsMod.getD 33 [] := by decide +kernel
theorem uRow34_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨34, by decide⟩ = uRowsMod.getD 34 [] := by decide +kernel
theorem uRow35_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨35, by decide⟩ = uRowsMod.getD 35 [] := by decide +kernel
theorem uRow36_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨36, by decide⟩ = uRowsMod.getD 36 [] := by decide +kernel
theorem uRow37_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨37, by decide⟩ = uRowsMod.getD 37 [] := by decide +kernel
theorem uRow38_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨38, by decide⟩ = uRowsMod.getD 38 [] := by decide +kernel
theorem uRow39_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨39, by decide⟩ = uRowsMod.getD 39 [] := by decide +kernel
theorem uRow40_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨40, by decide⟩ = uRowsMod.getD 40 [] := by decide +kernel
theorem uRow41_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨41, by decide⟩ = uRowsMod.getD 41 [] := by decide +kernel
theorem uRow42_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨42, by decide⟩ = uRowsMod.getD 42 [] := by decide +kernel
theorem uRow43_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨43, by decide⟩ = uRowsMod.getD 43 [] := by decide +kernel
theorem uRow44_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨44, by decide⟩ = uRowsMod.getD 44 [] := by decide +kernel
theorem uRow45_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨45, by decide⟩ = uRowsMod.getD 45 [] := by decide +kernel
theorem uRow46_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨46, by decide⟩ = uRowsMod.getD 46 [] := by decide +kernel
theorem uRow47_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨47, by decide⟩ = uRowsMod.getD 47 [] := by decide +kernel
theorem uRow48_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨48, by decide⟩ = uRowsMod.getD 48 [] := by decide +kernel
theorem uRow49_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨49, by decide⟩ = uRowsMod.getD 49 [] := by decide +kernel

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
theorem uRow63_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨63, by decide⟩ = uRowsMod.getD 63 [] := by decide +kernel
theorem uRow64_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨64, by decide⟩ = uRowsMod.getD 64 [] := by decide +kernel
theorem uRow65_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨65, by decide⟩ = uRowsMod.getD 65 [] := by decide +kernel
theorem uRow66_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨66, by decide⟩ = uRowsMod.getD 66 [] := by decide +kernel
theorem uRow67_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨67, by decide⟩ = uRowsMod.getD 67 [] := by decide +kernel
theorem uRow68_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨68, by decide⟩ = uRowsMod.getD 68 [] := by decide +kernel
theorem uRow69_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨69, by decide⟩ = uRowsMod.getD 69 [] := by decide +kernel
theorem uRow70_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨70, by decide⟩ = uRowsMod.getD 70 [] := by decide +kernel
theorem uRow71_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨71, by decide⟩ = uRowsMod.getD 71 [] := by decide +kernel
theorem uRow72_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨72, by decide⟩ = uRowsMod.getD 72 [] := by decide +kernel
theorem uRow73_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨73, by decide⟩ = uRowsMod.getD 73 [] := by decide +kernel
theorem uRow74_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨74, by decide⟩ = uRowsMod.getD 74 [] := by decide +kernel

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
theorem uRow90_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨90, by decide⟩ = uRowsMod.getD 90 [] := by decide +kernel
theorem uRow91_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨91, by decide⟩ = uRowsMod.getD 91 [] := by decide +kernel
theorem uRow92_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨92, by decide⟩ = uRowsMod.getD 92 [] := by decide +kernel
theorem uRow93_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨93, by decide⟩ = uRowsMod.getD 93 [] := by decide +kernel
theorem uRow94_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨94, by decide⟩ = uRowsMod.getD 94 [] := by decide +kernel
theorem uRow95_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨95, by decide⟩ = uRowsMod.getD 95 [] := by decide +kernel
theorem uRow96_ok : rowValsRect (reduceMat 1009 rowMatrix) ⟨96, by decide⟩ = uRowsMod.getD 96 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK21L3D9
