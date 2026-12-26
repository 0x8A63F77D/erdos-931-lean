module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenData0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenData1
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenData2
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenData3

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
def fourthOpenGroups : List ZJetGroup := fourthOpenBatch0 ++ fourthOpenBatch1 ++ fourthOpenBatch2 ++ fourthOpenBatch3
theorem fourthOpenSupport : supportCellTest fourthOpenGroups 8 9 6 = true := by
  simp only [fourthOpenGroups, supportCell_append, fourthOpenSupport0, fourthOpenSupport1, fourthOpenSupport2, fourthOpenSupport3]
  rfl
theorem fourthOpenExponentBound : ∀ g ∈ fourthOpenGroups, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
  intro g hg
  exact scaleExponentBound g.exponent (supportCell_sound fourthOpenGroups 8 9 6 fourthOpenSupport g hg).1.1
theorem fourthOpenHeadLen : (headCoeffs fourthOpenGroups 26 (-10)).length ≤ 20 := by decide +kernel
theorem fourthOpenHeadCheck : posCoeffsTest (homogenize 8 9 6 6 19 (headCoeffs fourthOpenGroups 26 (-10))) = true := by decide +kernel
theorem fourthOpenPos : ∀ z : ℚ, (4/3:ℚ) < z → z < (3/2:ℚ) → 0 < (fourthOpenGroups.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent z)).sum := by
  intro z ha hb
  have hα : (((8:ℤ):ℚ)/((6:ℤ):ℚ)) = (4/3:ℚ) := by norm_num
  have hβ : (((9:ℤ):ℚ)/((6:ℤ):ℚ)) = (3/2:ℚ) := by norm_num
  exact cell_headPositive fourthOpenGroups 8 9 6 (by norm_num) fourthOpenHeadLen fourthOpenHeadCheck z
    (by rw [hα]; exact ha) (by rw [hβ]; exact hb)

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenSupport
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenPos
