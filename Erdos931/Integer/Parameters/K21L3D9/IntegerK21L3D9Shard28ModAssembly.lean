module
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9Shard24ModRows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK21L3D9
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

theorem rowMatrix_eq : reduceMat 1009 rowMatrix = matrixOfRowsRect (p := 1009) (R := 97) (N := 108) uRowsMod := by
  have hOK := rowsOK_spec (p := 1009) (rowsLen := 97) (colsLen := 108) uRowsOK
  apply eq_matrixOfRowsRect (p := 1009) (R := 97) (N := 108) _ uRowsMod hOK.1 hOK.2.1 hOK.2.2
  intro i
  fin_cases i
  · exact uRow0_ok
  · exact uRow1_ok
  · exact uRow2_ok
  · exact uRow3_ok
  · exact uRow4_ok
  · exact uRow5_ok
  · exact uRow6_ok
  · exact uRow7_ok
  · exact uRow8_ok
  · exact uRow9_ok
  · exact uRow10_ok
  · exact uRow11_ok
  · exact uRow12_ok
  · exact uRow13_ok
  · exact uRow14_ok
  · exact uRow15_ok
  · exact uRow16_ok
  · exact uRow17_ok
  · exact uRow18_ok
  · exact uRow19_ok
  · exact uRow20_ok
  · exact uRow21_ok
  · exact uRow22_ok
  · exact uRow23_ok
  · exact uRow24_ok
  · exact uRow25_ok
  · exact uRow26_ok
  · exact uRow27_ok
  · exact uRow28_ok
  · exact uRow29_ok
  · exact uRow30_ok
  · exact uRow31_ok
  · exact uRow32_ok
  · exact uRow33_ok
  · exact uRow34_ok
  · exact uRow35_ok
  · exact uRow36_ok
  · exact uRow37_ok
  · exact uRow38_ok
  · exact uRow39_ok
  · exact uRow40_ok
  · exact uRow41_ok
  · exact uRow42_ok
  · exact uRow43_ok
  · exact uRow44_ok
  · exact uRow45_ok
  · exact uRow46_ok
  · exact uRow47_ok
  · exact uRow48_ok
  · exact uRow49_ok
  · exact uRow50_ok
  · exact uRow51_ok
  · exact uRow52_ok
  · exact uRow53_ok
  · exact uRow54_ok
  · exact uRow55_ok
  · exact uRow56_ok
  · exact uRow57_ok
  · exact uRow58_ok
  · exact uRow59_ok
  · exact uRow60_ok
  · exact uRow61_ok
  · exact uRow62_ok
  · exact uRow63_ok
  · exact uRow64_ok
  · exact uRow65_ok
  · exact uRow66_ok
  · exact uRow67_ok
  · exact uRow68_ok
  · exact uRow69_ok
  · exact uRow70_ok
  · exact uRow71_ok
  · exact uRow72_ok
  · exact uRow73_ok
  · exact uRow74_ok
  · exact uRow75_ok
  · exact uRow76_ok
  · exact uRow77_ok
  · exact uRow78_ok
  · exact uRow79_ok
  · exact uRow80_ok
  · exact uRow81_ok
  · exact uRow82_ok
  · exact uRow83_ok
  · exact uRow84_ok
  · exact uRow85_ok
  · exact uRow86_ok
  · exact uRow87_ok
  · exact uRow88_ok
  · exact uRow89_ok
  · exact uRow90_ok
  · exact uRow91_ok
  · exact uRow92_ok
  · exact uRow93_ok
  · exact uRow94_ok
  · exact uRow95_ok
  · exact uRow96_ok
end
end Conjectures.Erdos.P931.IntegerK21L3D9
