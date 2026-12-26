module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenData0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenData1
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenData2
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenData3
public import Erdos931.Triple.Jets.JetThirdPositivity

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

def firstOpenGroups : List ZJetGroup :=
  firstOpenBatch0 ++ firstOpenBatch1 ++ firstOpenBatch2 ++ firstOpenBatch3

theorem supportOpen_append (as bs : List ZJetGroup) :
    supportOpenTest (as++bs) = (supportOpenTest as && supportOpenTest bs) := by
  simp only [supportOpenTest, List.all_append]

theorem firstOpenSupport : supportOpenTest firstOpenGroups = true := by
  simp only [firstOpenGroups, supportOpen_append, firstOpenSupport0, firstOpenSupport1,
    firstOpenSupport2, firstOpenSupport3]
  rfl

theorem firstOpenExponentBound : ∀ g ∈ firstOpenGroups,
    g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
  intro g hg
  exact scaleExponentBound g.exponent (supportOpen_sound firstOpenGroups firstOpenSupport g hg).1.1

theorem firstOpenHeadLen : (headCoeffs firstOpenGroups 26 (-10)).length ≤ 20 := by decide +kernel

theorem firstOpenHeadCheck :
    posCoeffsTest (homogenize 6 7 6 6 19 (headCoeffs firstOpenGroups 26 (-10))) = true := by decide +kernel

theorem firstOpenPos : ∀ z : ℚ, 1 < z → z < 7/6 →
    0 < (firstOpenGroups.map (fun g =>
      (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent z)).sum :=
  firstOpen_headPositive firstOpenGroups firstOpenHeadLen firstOpenHeadCheck

def firstOpenRow (z : Coord) : ℤ := exactRowZ firstOpenGroups 0 0 (-12) 12 0 0 z

theorem firstOpenRow_semantic (z : Coord) (hz : firstOpenRow z = 0) :
    coeff3 (coeff2 (fullExpansion (firstOpenGroups.map ZJetGroup.toQ) 0 0 (-1) 1) 0 0)
      z.a z.b z.c = 0 :=
  exactRowZ_sound firstOpenGroups 0 0 (-12) 12 (-1) 1 (by norm_num) (by norm_num)
    firstOpenExponentBound 0 0 z hz

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenPos
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenRow_semantic
