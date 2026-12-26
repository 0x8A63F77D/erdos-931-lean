module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType1
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType2
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType3
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType5
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType6
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType7
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType8
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType9
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType11
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType12
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType13
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType14
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType15
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType17
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType18
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType19
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType20
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType21
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType22
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType23
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType24

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenAllTypes : localTypes = [⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 0, 1, 3⟩, ⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 4⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 2⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 0, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 3⟩, ⟨1, 1, 1, 4⟩, ⟨1, 1, 1, 5⟩, ⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 1, 2, 3⟩, ⟨1, 1, 3, 1⟩] := by decide +kernel
theorem thirdOpenAllBlocks : allBlocksCheck thirdOpenCachedGroups = true := by
  unfold allBlocksCheck
  rw [thirdOpenAllTypes]
  simp only [List.all_cons, List.all_nil, thirdOpenT0, thirdOpenT1, thirdOpenT2, thirdOpenT3, thirdOpenT4, thirdOpenT5, thirdOpenT6, thirdOpenT7, thirdOpenT8, thirdOpenT9, thirdOpenT10, thirdOpenT11, thirdOpenT12, thirdOpenT13, thirdOpenT14, thirdOpenT15, thirdOpenT16, thirdOpenT17, thirdOpenT18, thirdOpenT19, thirdOpenT20, thirdOpenT21, thirdOpenT22, thirdOpenT23, thirdOpenT24]
  rfl
theorem thirdOpenAllContracted (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    contractedRow (thirdOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r a₀ b₀ z.a z.b z.c = 0 := by
  have hw : ∀ g ∈ thirdOpenCachedGroups.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
    rw [thirdOpenCachedSource]
    exact thirdOpenExponentBound
  have h := allTaylor_blocks thirdOpenCachedGroups thirdOpenCachedValid hw thirdOpenAllBlocks t a₀ b₀ z hi hj hx hy hh hz
  rw [thirdOpenCachedSource, fullTaylor_factor] at h
  exact h

#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenAllContracted

end Conjectures.Erdos.P931.JetThirdCore
