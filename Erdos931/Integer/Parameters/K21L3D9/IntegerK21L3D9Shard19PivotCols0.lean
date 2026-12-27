module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard15InvChecks0

@[expose] public section


namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem bCol0_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨0, by decide⟩ = bCols.getD 0 [] := by decide +kernel
theorem bCol1_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨1, by decide⟩ = bCols.getD 1 [] := by decide +kernel
theorem bCol2_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨2, by decide⟩ = bCols.getD 2 [] := by decide +kernel
theorem bCol3_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨3, by decide⟩ = bCols.getD 3 [] := by decide +kernel
theorem bCol4_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨4, by decide⟩ = bCols.getD 4 [] := by decide +kernel
theorem bCol5_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨5, by decide⟩ = bCols.getD 5 [] := by decide +kernel
theorem bCol6_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨6, by decide⟩ = bCols.getD 6 [] := by decide +kernel
theorem bCol7_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨7, by decide⟩ = bCols.getD 7 [] := by decide +kernel
theorem bCol8_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨8, by decide⟩ = bCols.getD 8 [] := by decide +kernel
theorem bCol9_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨9, by decide⟩ = bCols.getD 9 [] := by decide +kernel
theorem bCol10_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨10, by decide⟩ = bCols.getD 10 [] := by decide +kernel
theorem bCol11_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨11, by decide⟩ = bCols.getD 11 [] := by decide +kernel
theorem bCol12_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨12, by decide⟩ = bCols.getD 12 [] := by decide +kernel
theorem bCol13_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨13, by decide⟩ = bCols.getD 13 [] := by decide +kernel
theorem bCol14_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨14, by decide⟩ = bCols.getD 14 [] := by decide +kernel
theorem bCol15_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨15, by decide⟩ = bCols.getD 15 [] := by decide +kernel
theorem bCol16_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨16, by decide⟩ = bCols.getD 16 [] := by decide +kernel
theorem bCol17_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨17, by decide⟩ = bCols.getD 17 [] := by decide +kernel
theorem bCol18_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨18, by decide⟩ = bCols.getD 18 [] := by decide +kernel
theorem bCol19_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨19, by decide⟩ = bCols.getD 19 [] := by decide +kernel
theorem bCol20_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨20, by decide⟩ = bCols.getD 20 [] := by decide +kernel
theorem bCol21_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨21, by decide⟩ = bCols.getD 21 [] := by decide +kernel
theorem bCol22_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨22, by decide⟩ = bCols.getD 22 [] := by decide +kernel
theorem bCol23_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨23, by decide⟩ = bCols.getD 23 [] := by decide +kernel
theorem bCol24_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨24, by decide⟩ = bCols.getD 24 [] := by decide +kernel

theorem bCol25_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨25, by decide⟩ = bCols.getD 25 [] := by decide +kernel
theorem bCol26_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨26, by decide⟩ = bCols.getD 26 [] := by decide +kernel
theorem bCol27_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨27, by decide⟩ = bCols.getD 27 [] := by decide +kernel
theorem bCol28_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨28, by decide⟩ = bCols.getD 28 [] := by decide +kernel
theorem bCol29_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨29, by decide⟩ = bCols.getD 29 [] := by decide +kernel
theorem bCol30_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨30, by decide⟩ = bCols.getD 30 [] := by decide +kernel
theorem bCol31_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨31, by decide⟩ = bCols.getD 31 [] := by decide +kernel
theorem bCol32_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨32, by decide⟩ = bCols.getD 32 [] := by decide +kernel
theorem bCol33_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨33, by decide⟩ = bCols.getD 33 [] := by decide +kernel
theorem bCol34_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨34, by decide⟩ = bCols.getD 34 [] := by decide +kernel
theorem bCol35_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨35, by decide⟩ = bCols.getD 35 [] := by decide +kernel
theorem bCol36_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨36, by decide⟩ = bCols.getD 36 [] := by decide +kernel
theorem bCol37_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨37, by decide⟩ = bCols.getD 37 [] := by decide +kernel
theorem bCol38_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨38, by decide⟩ = bCols.getD 38 [] := by decide +kernel
theorem bCol39_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨39, by decide⟩ = bCols.getD 39 [] := by decide +kernel
theorem bCol40_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨40, by decide⟩ = bCols.getD 40 [] := by decide +kernel
theorem bCol41_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨41, by decide⟩ = bCols.getD 41 [] := by decide +kernel
theorem bCol42_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨42, by decide⟩ = bCols.getD 42 [] := by decide +kernel
theorem bCol43_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨43, by decide⟩ = bCols.getD 43 [] := by decide +kernel
theorem bCol44_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨44, by decide⟩ = bCols.getD 44 [] := by decide +kernel
theorem bCol45_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨45, by decide⟩ = bCols.getD 45 [] := by decide +kernel
theorem bCol46_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨46, by decide⟩ = bCols.getD 46 [] := by decide +kernel
theorem bCol47_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨47, by decide⟩ = bCols.getD 47 [] := by decide +kernel
theorem bCol48_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨48, by decide⟩ = bCols.getD 48 [] := by decide +kernel
theorem bCol49_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨49, by decide⟩ = bCols.getD 49 [] := by decide +kernel

theorem bCol50_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨50, by decide⟩ = bCols.getD 50 [] := by decide +kernel
theorem bCol51_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨51, by decide⟩ = bCols.getD 51 [] := by decide +kernel
theorem bCol52_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨52, by decide⟩ = bCols.getD 52 [] := by decide +kernel
theorem bCol53_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨53, by decide⟩ = bCols.getD 53 [] := by decide +kernel
theorem bCol54_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨54, by decide⟩ = bCols.getD 54 [] := by decide +kernel
theorem bCol55_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨55, by decide⟩ = bCols.getD 55 [] := by decide +kernel
theorem bCol56_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨56, by decide⟩ = bCols.getD 56 [] := by decide +kernel
theorem bCol57_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨57, by decide⟩ = bCols.getD 57 [] := by decide +kernel
theorem bCol58_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨58, by decide⟩ = bCols.getD 58 [] := by decide +kernel
theorem bCol59_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨59, by decide⟩ = bCols.getD 59 [] := by decide +kernel
theorem bCol60_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨60, by decide⟩ = bCols.getD 60 [] := by decide +kernel
theorem bCol61_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨61, by decide⟩ = bCols.getD 61 [] := by decide +kernel
theorem bCol62_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨62, by decide⟩ = bCols.getD 62 [] := by decide +kernel
theorem bCol63_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨63, by decide⟩ = bCols.getD 63 [] := by decide +kernel
theorem bCol64_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨64, by decide⟩ = bCols.getD 64 [] := by decide +kernel
theorem bCol65_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨65, by decide⟩ = bCols.getD 65 [] := by decide +kernel
theorem bCol66_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨66, by decide⟩ = bCols.getD 66 [] := by decide +kernel
theorem bCol67_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨67, by decide⟩ = bCols.getD 67 [] := by decide +kernel
theorem bCol68_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨68, by decide⟩ = bCols.getD 68 [] := by decide +kernel
theorem bCol69_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨69, by decide⟩ = bCols.getD 69 [] := by decide +kernel
theorem bCol70_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨70, by decide⟩ = bCols.getD 70 [] := by decide +kernel
theorem bCol71_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨71, by decide⟩ = bCols.getD 71 [] := by decide +kernel
theorem bCol72_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨72, by decide⟩ = bCols.getD 72 [] := by decide +kernel
theorem bCol73_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨73, by decide⟩ = bCols.getD 73 [] := by decide +kernel
theorem bCol74_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨74, by decide⟩ = bCols.getD 74 [] := by decide +kernel

theorem bCol75_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨75, by decide⟩ = bCols.getD 75 [] := by decide +kernel
theorem bCol76_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨76, by decide⟩ = bCols.getD 76 [] := by decide +kernel
theorem bCol77_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨77, by decide⟩ = bCols.getD 77 [] := by decide +kernel
theorem bCol78_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨78, by decide⟩ = bCols.getD 78 [] := by decide +kernel
theorem bCol79_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨79, by decide⟩ = bCols.getD 79 [] := by decide +kernel
theorem bCol80_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨80, by decide⟩ = bCols.getD 80 [] := by decide +kernel
theorem bCol81_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨81, by decide⟩ = bCols.getD 81 [] := by decide +kernel
theorem bCol82_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨82, by decide⟩ = bCols.getD 82 [] := by decide +kernel
theorem bCol83_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨83, by decide⟩ = bCols.getD 83 [] := by decide +kernel
theorem bCol84_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨84, by decide⟩ = bCols.getD 84 [] := by decide +kernel
theorem bCol85_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨85, by decide⟩ = bCols.getD 85 [] := by decide +kernel
theorem bCol86_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨86, by decide⟩ = bCols.getD 86 [] := by decide +kernel
theorem bCol87_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨87, by decide⟩ = bCols.getD 87 [] := by decide +kernel
theorem bCol88_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨88, by decide⟩ = bCols.getD 88 [] := by decide +kernel
theorem bCol89_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨89, by decide⟩ = bCols.getD 89 [] := by decide +kernel
theorem bCol90_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨90, by decide⟩ = bCols.getD 90 [] := by decide +kernel
theorem bCol91_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨91, by decide⟩ = bCols.getD 91 [] := by decide +kernel
theorem bCol92_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨92, by decide⟩ = bCols.getD 92 [] := by decide +kernel
theorem bCol93_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨93, by decide⟩ = bCols.getD 93 [] := by decide +kernel
theorem bCol94_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨94, by decide⟩ = bCols.getD 94 [] := by decide +kernel
theorem bCol95_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨95, by decide⟩ = bCols.getD 95 [] := by decide +kernel
theorem bCol96_ok : colVals (reduceMat 1009 (pivotBlock rowMatrix pivot)) ⟨96, by decide⟩ = bCols.getD 96 [] := by decide +kernel
end
end Conjectures.Erdos.P931.IntegerK21L3D9
