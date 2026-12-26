module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenData0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenData1
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenData2
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenData3

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
def secondOpenGroups : List ZJetGroup := secondOpenBatch0 ++ secondOpenBatch1 ++ secondOpenBatch2 ++ secondOpenBatch3
theorem secondOpenSupport : supportCellTest secondOpenGroups 28 30 24 = true := by
  simp only [secondOpenGroups, supportCell_append, secondOpenSupport0, secondOpenSupport1, secondOpenSupport2, secondOpenSupport3]
  rfl
theorem secondOpenExponentBound : ∀ g ∈ secondOpenGroups, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
  intro g hg
  exact scaleExponentBound g.exponent (supportCell_sound secondOpenGroups 28 30 24 secondOpenSupport g hg).1.1
theorem secondOpenHeadLen : (headCoeffs secondOpenGroups 26 (-10)).length ≤ 20 := by decide +kernel
theorem secondOpenHeadCheck : posCoeffsTest (homogenize 28 30 24 24 19 (headCoeffs secondOpenGroups 26 (-10))) = true := by decide +kernel
theorem secondOpenPos : ∀ z : ℚ, (7/6:ℚ) < z → z < (5/4:ℚ) → 0 < (secondOpenGroups.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent z)).sum := by
  intro z ha hb
  have hα : (((28:ℤ):ℚ)/((24:ℤ):ℚ)) = (7/6:ℚ) := by norm_num
  have hβ : (((30:ℤ):ℚ)/((24:ℤ):ℚ)) = (5/4:ℚ) := by norm_num
  exact cell_headPositive secondOpenGroups 28 30 24 (by norm_num) secondOpenHeadLen secondOpenHeadCheck z
    (by rw [hα]; exact ha) (by rw [hβ]; exact hb)

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenSupport
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenPos
