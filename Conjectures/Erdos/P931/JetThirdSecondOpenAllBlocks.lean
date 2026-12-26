module
public import Conjectures.Erdos.P931.JetThirdSecondOpenType0
public import Conjectures.Erdos.P931.JetThirdSecondOpenType1
public import Conjectures.Erdos.P931.JetThirdSecondOpenType2
public import Conjectures.Erdos.P931.JetThirdSecondOpenType3
public import Conjectures.Erdos.P931.JetThirdSecondOpenType4
public import Conjectures.Erdos.P931.JetThirdSecondOpenType5
public import Conjectures.Erdos.P931.JetThirdSecondOpenType6
public import Conjectures.Erdos.P931.JetThirdSecondOpenType7
public import Conjectures.Erdos.P931.JetThirdSecondOpenType8
public import Conjectures.Erdos.P931.JetThirdSecondOpenType9
public import Conjectures.Erdos.P931.JetThirdSecondOpenType10
public import Conjectures.Erdos.P931.JetThirdSecondOpenType11
public import Conjectures.Erdos.P931.JetThirdSecondOpenType12
public import Conjectures.Erdos.P931.JetThirdSecondOpenType13
public import Conjectures.Erdos.P931.JetThirdSecondOpenType14
public import Conjectures.Erdos.P931.JetThirdSecondOpenType15
public import Conjectures.Erdos.P931.JetThirdSecondOpenType16
public import Conjectures.Erdos.P931.JetThirdSecondOpenType17
public import Conjectures.Erdos.P931.JetThirdSecondOpenType18
public import Conjectures.Erdos.P931.JetThirdSecondOpenType19
public import Conjectures.Erdos.P931.JetThirdSecondOpenType20
public import Conjectures.Erdos.P931.JetThirdSecondOpenType21
public import Conjectures.Erdos.P931.JetThirdSecondOpenType22
public import Conjectures.Erdos.P931.JetThirdSecondOpenType23
public import Conjectures.Erdos.P931.JetThirdSecondOpenType24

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
