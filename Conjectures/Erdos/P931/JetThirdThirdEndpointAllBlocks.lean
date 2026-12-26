module
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType0
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType1
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType2
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType3
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType4
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType5
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType6
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType7
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType8
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType9
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType10
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType11
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType12
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType13
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType14
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType15
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType16
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType17
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType18
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType19
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType20
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType21
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType22
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType23
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType24

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointAllTypes : localTypes = [⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 0, 1, 3⟩, ⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 4⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 2⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 0, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 3⟩, ⟨1, 1, 1, 4⟩, ⟨1, 1, 1, 5⟩, ⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 1, 2, 3⟩, ⟨1, 1, 3, 1⟩] := by decide +kernel
theorem thirdEndpointAllBlocks : allBlocksCheck thirdEndpointCachedGroups = true := by
  unfold allBlocksCheck
  rw [thirdEndpointAllTypes]
  simp only [List.all_cons, List.all_nil, thirdEndpointT0, thirdEndpointT1, thirdEndpointT2, thirdEndpointT3, thirdEndpointT4, thirdEndpointT5, thirdEndpointT6, thirdEndpointT7, thirdEndpointT8, thirdEndpointT9, thirdEndpointT10, thirdEndpointT11, thirdEndpointT12, thirdEndpointT13, thirdEndpointT14, thirdEndpointT15, thirdEndpointT16, thirdEndpointT17, thirdEndpointT18, thirdEndpointT19, thirdEndpointT20, thirdEndpointT21, thirdEndpointT22, thirdEndpointT23, thirdEndpointT24]
  rfl
theorem thirdEndpointAllContracted (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    contractedRow (thirdEndpointGroups.map ZJetGroup.toQ) t.i t.j t.p t.r a₀ b₀ z.a z.b z.c = 0 := by
  have hw : ∀ g ∈ thirdEndpointCachedGroups.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
    rw [thirdEndpointCachedSource]
    exact thirdEndpointExponentBound
  have h := allTaylor_blocks thirdEndpointCachedGroups thirdEndpointCachedValid hw thirdEndpointAllBlocks t a₀ b₀ z hi hj hx hy hh hz
  rw [thirdEndpointCachedSource, fullTaylor_factor] at h
  exact h

#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointAllContracted

end Conjectures.Erdos.P931.JetThirdCore
