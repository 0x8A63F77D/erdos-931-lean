module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenData0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenData1
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenData2
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenData3

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
def thirdOpenGroups : List ZJetGroup := thirdOpenBatch0 ++ thirdOpenBatch1 ++ thirdOpenBatch2 ++ thirdOpenBatch3
theorem thirdOpenSupport : supportCellTest thirdOpenGroups 15 16 12 = true := by
  simp only [thirdOpenGroups, supportCell_append, thirdOpenSupport0, thirdOpenSupport1, thirdOpenSupport2, thirdOpenSupport3]
  rfl
theorem thirdOpenExponentBound : ∀ g ∈ thirdOpenGroups, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
  intro g hg
  exact scaleExponentBound g.exponent (supportCell_sound thirdOpenGroups 15 16 12 thirdOpenSupport g hg).1.1
theorem thirdOpenHeadLen : (headCoeffs thirdOpenGroups 26 (-10)).length ≤ 20 := by decide +kernel
theorem thirdOpenHeadCheck : posCoeffsTest (homogenize 15 16 12 12 19 (headCoeffs thirdOpenGroups 26 (-10))) = true := by decide +kernel
theorem thirdOpenPos : ∀ z : ℚ, (5/4:ℚ) < z → z < (4/3:ℚ) → 0 < (thirdOpenGroups.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent z)).sum := by
  intro z ha hb
  have hα : (((15:ℤ):ℚ)/((12:ℤ):ℚ)) = (5/4:ℚ) := by norm_num
  have hβ : (((16:ℤ):ℚ)/((12:ℤ):ℚ)) = (4/3:ℚ) := by norm_num
  exact cell_headPositive thirdOpenGroups 15 16 12 (by norm_num) thirdOpenHeadLen thirdOpenHeadCheck z
    (by rw [hα]; exact ha) (by rw [hβ]; exact hb)

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenSupport
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenPos
