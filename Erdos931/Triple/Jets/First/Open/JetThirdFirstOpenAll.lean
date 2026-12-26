module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType1
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType2
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType3
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType5
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType6
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType7
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType8
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType9
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType11
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType12
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType13
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType14
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType15
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType17
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType18
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType19
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType20
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType21
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType22
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType23
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType24
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenAllTypes : localTypes = [⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 2⟩, ⟨0, 0, 1, 3⟩, ⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 4⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 1, 2⟩, ⟨1, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 0, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 1, 3⟩, ⟨1, 1, 1, 4⟩, ⟨1, 1, 1, 5⟩, ⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 1, 2, 3⟩, ⟨1, 1, 3, 1⟩] := by decide +kernel

theorem firstOpenAllBlocks : allBlocksCheck firstOpenCachedGroups = true := by
  unfold allBlocksCheck
  rw [firstOpenAllTypes]
  simp only [List.all_cons, List.all_nil, firstOpenT0, firstOpenT1, firstOpenT2, firstOpenT3, firstOpenT4, firstOpenT5, firstOpenT6, firstOpenT7, firstOpenT8, firstOpenT9, firstOpenT10, firstOpenT11, firstOpenT12, firstOpenT13, firstOpenT14, firstOpenT15, firstOpenT16, firstOpenT17, firstOpenT18, firstOpenT19, firstOpenT20, firstOpenT21, firstOpenT22, firstOpenT23, firstOpenT24]
  rfl

theorem firstOpenAllTaylor (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    coeff3 (coeff2 (fullExpansion (firstOpenGroups.map ZJetGroup.toQ)
      t.i t.j t.p t.r) a₀ b₀) z.a z.b z.c = 0 := by
  have hweight : ∀ g ∈ firstOpenCachedGroups.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19 := by
    rw [firstOpenCachedSource]
    exact firstOpenExponentBound
  have h := allTaylor_blocks firstOpenCachedGroups firstOpenCachedValid hweight firstOpenAllBlocks
    t a₀ b₀ z hi hj hx hy hh hz
  rwa [firstOpenCachedSource] at h

theorem firstOpenAllContracted (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    contractedRow (firstOpenGroups.map ZJetGroup.toQ) t.i t.j t.p t.r a₀ b₀ z.a z.b z.c = 0 := by
  rw [← fullTaylor_factor]
  exact firstOpenAllTaylor t a₀ b₀ z hi hj hx hy hh hz

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenAllTaylor
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenAllContracted
