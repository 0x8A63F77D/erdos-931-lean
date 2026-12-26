module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType1
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType2
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType3
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType5
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType6
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType7
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType8
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType9
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType11
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType12
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType13
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType14
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType15
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType17
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType18
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType19
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType20
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType21
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType22
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType23
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType24

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenAllTypes : localTypes = [⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 0, 1, 3⟩, ⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 4⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 2⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 0, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 3⟩, ⟨1, 1, 1, 4⟩, ⟨1, 1, 1, 5⟩, ⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 1, 2, 3⟩, ⟨1, 1, 3, 1⟩] := by decide +kernel
theorem fourthOpenAllBlocks : allBlocksCheck fourthOpenCachedGroups = true := by
  unfold allBlocksCheck
  rw [fourthOpenAllTypes]
  simp only [List.all_cons, List.all_nil, fourthOpenT0, fourthOpenT1, fourthOpenT2, fourthOpenT3, fourthOpenT4, fourthOpenT5, fourthOpenT6, fourthOpenT7, fourthOpenT8, fourthOpenT9, fourthOpenT10, fourthOpenT11, fourthOpenT12, fourthOpenT13, fourthOpenT14, fourthOpenT15, fourthOpenT16, fourthOpenT17, fourthOpenT18, fourthOpenT19, fourthOpenT20, fourthOpenT21, fourthOpenT22, fourthOpenT23, fourthOpenT24]
  rfl
theorem fourthOpenAllContracted (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    contractedRow (fourthOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r a₀ b₀ z.a z.b z.c = 0 := by
  have hw : ∀ g ∈ fourthOpenCachedGroups.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
    rw [fourthOpenCachedSource]
    exact fourthOpenExponentBound
  have h := allTaylor_blocks fourthOpenCachedGroups fourthOpenCachedValid hw fourthOpenAllBlocks t a₀ b₀ z hi hj hx hy hh hz
  rw [fourthOpenCachedSource, fullTaylor_factor] at h
  exact h

#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenAllContracted

end Conjectures.Erdos.P931.JetThirdCore
