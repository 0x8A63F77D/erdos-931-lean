module
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType0
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType1
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType2
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType3
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType4
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType5
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType6
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType7
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType8
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType9
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType10
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType11
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType12
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType13
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType14
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType15
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType16
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType17
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType18
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType19
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType20
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType21
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType22
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType23
public import Conjectures.Erdos.P931.JetThirdFirstEndpointType24

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointAllTypes : localTypes = [⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 0, 1, 3⟩, ⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 4⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 2⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 0, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 3⟩, ⟨1, 1, 1, 4⟩, ⟨1, 1, 1, 5⟩, ⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 1, 2, 3⟩, ⟨1, 1, 3, 1⟩] := by decide +kernel
theorem firstEndpointAllBlocks : allBlocksCheck firstEndpointCachedGroups = true := by
  unfold allBlocksCheck
  rw [firstEndpointAllTypes]
  simp only [List.all_cons, List.all_nil, firstEndpointT0, firstEndpointT1, firstEndpointT2, firstEndpointT3, firstEndpointT4, firstEndpointT5, firstEndpointT6, firstEndpointT7, firstEndpointT8, firstEndpointT9, firstEndpointT10, firstEndpointT11, firstEndpointT12, firstEndpointT13, firstEndpointT14, firstEndpointT15, firstEndpointT16, firstEndpointT17, firstEndpointT18, firstEndpointT19, firstEndpointT20, firstEndpointT21, firstEndpointT22, firstEndpointT23, firstEndpointT24]
  rfl
theorem firstEndpointAllContracted (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    contractedRow (firstEndpointGroups.map ZJetGroup.toQ) t.i t.j t.p t.r a₀ b₀ z.a z.b z.c = 0 := by
  have hw : ∀ g ∈ firstEndpointCachedGroups.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
    rw [firstEndpointCachedSource]
    exact firstEndpointExponentBound
  have h := allTaylor_blocks firstEndpointCachedGroups firstEndpointCachedValid hw firstEndpointAllBlocks t a₀ b₀ z hi hj hx hy hh hz
  rw [firstEndpointCachedSource, fullTaylor_factor] at h
  exact h

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointAllContracted

end Conjectures.Erdos.P931.JetThirdCore
