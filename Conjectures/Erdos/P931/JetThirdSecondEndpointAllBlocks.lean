module
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType0
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType1
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType2
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType3
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType4
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType5
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType6
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType7
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType8
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType9
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType10
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType11
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType12
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType13
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType14
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType15
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType16
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType17
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType18
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType19
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType20
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType21
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType22
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType23
public import Conjectures.Erdos.P931.JetThirdSecondEndpointType24

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointAllTypes : localTypes = [⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 0, 1, 3⟩, ⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 4⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 2⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 0, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 3⟩, ⟨1, 1, 1, 4⟩, ⟨1, 1, 1, 5⟩, ⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 1, 2, 3⟩, ⟨1, 1, 3, 1⟩] := by decide +kernel
theorem secondEndpointAllBlocks : allBlocksCheck secondEndpointCachedGroups = true := by
  unfold allBlocksCheck
  rw [secondEndpointAllTypes]
  simp only [List.all_cons, List.all_nil, secondEndpointT0, secondEndpointT1, secondEndpointT2, secondEndpointT3, secondEndpointT4, secondEndpointT5, secondEndpointT6, secondEndpointT7, secondEndpointT8, secondEndpointT9, secondEndpointT10, secondEndpointT11, secondEndpointT12, secondEndpointT13, secondEndpointT14, secondEndpointT15, secondEndpointT16, secondEndpointT17, secondEndpointT18, secondEndpointT19, secondEndpointT20, secondEndpointT21, secondEndpointT22, secondEndpointT23, secondEndpointT24]
  rfl
theorem secondEndpointAllContracted (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    contractedRow (secondEndpointGroups.map ZJetGroup.toQ) t.i t.j t.p t.r a₀ b₀ z.a z.b z.c = 0 := by
  have hw : ∀ g ∈ secondEndpointCachedGroups.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
    rw [secondEndpointCachedSource]
    exact secondEndpointExponentBound
  have h := allTaylor_blocks secondEndpointCachedGroups secondEndpointCachedValid hw secondEndpointAllBlocks t a₀ b₀ z hi hj hx hy hh hz
  rw [secondEndpointCachedSource, fullTaylor_factor] at h
  exact h

#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointAllContracted

end Conjectures.Erdos.P931.JetThirdCore
