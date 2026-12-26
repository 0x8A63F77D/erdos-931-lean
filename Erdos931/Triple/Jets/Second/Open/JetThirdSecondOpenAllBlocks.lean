module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType1
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType2
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType3
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType5
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType6
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType7
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType8
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType9
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType11
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType12
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType13
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType14
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType15
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType17
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType18
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType19
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType20
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType21
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType22
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType23
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType24

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenAllTypes : localTypes = [⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 0, 1, 3⟩, ⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 4⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 2⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 0, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 3⟩, ⟨1, 1, 1, 4⟩, ⟨1, 1, 1, 5⟩, ⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 1, 2, 3⟩, ⟨1, 1, 3, 1⟩] := by decide +kernel
theorem secondOpenAllBlocks : allBlocksCheck secondOpenCachedGroups = true := by
  unfold allBlocksCheck
  rw [secondOpenAllTypes]
  simp only [List.all_cons, List.all_nil, secondOpenT0, secondOpenT1, secondOpenT2, secondOpenT3, secondOpenT4, secondOpenT5, secondOpenT6, secondOpenT7, secondOpenT8, secondOpenT9, secondOpenT10, secondOpenT11, secondOpenT12, secondOpenT13, secondOpenT14, secondOpenT15, secondOpenT16, secondOpenT17, secondOpenT18, secondOpenT19, secondOpenT20, secondOpenT21, secondOpenT22, secondOpenT23, secondOpenT24]
  rfl
theorem secondOpenAllContracted (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    contractedRow (secondOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r a₀ b₀ z.a z.b z.c = 0 := by
  have hw : ∀ g ∈ secondOpenCachedGroups.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
    rw [secondOpenCachedSource]
    exact secondOpenExponentBound
  have h := allTaylor_blocks secondOpenCachedGroups secondOpenCachedValid hw secondOpenAllBlocks t a₀ b₀ z hi hj hx hy hh hz
  rw [secondOpenCachedSource, fullTaylor_factor] at h
  exact h

#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenAllContracted

end Conjectures.Erdos.P931.JetThirdCore
