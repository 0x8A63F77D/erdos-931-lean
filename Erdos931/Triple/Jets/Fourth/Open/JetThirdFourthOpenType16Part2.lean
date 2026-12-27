module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B2S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B2S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B2S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B2J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 12 fourthOpenT16B2S0 fourthOpenT16B2S12
theorem fourthOpenT16B2J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 12 fourthOpenT16B2J24 fourthOpenT16B2S24
theorem fourthOpenT16B2J41 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 5 fourthOpenT16B2J36 fourthOpenT16B2S36
theorem fourthOpenT16B2 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 41 (by decide +kernel) fourthOpenT16B2J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B2
theorem fourthOpenT16B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B3S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B3S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B3J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 12 fourthOpenT16B3S0 fourthOpenT16B3S12
theorem fourthOpenT16B3J31 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 7 fourthOpenT16B3J24 fourthOpenT16B3S24
theorem fourthOpenT16B3 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 31 (by decide +kernel) fourthOpenT16B3J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B3

end Conjectures.Erdos.P931.JetThirdCore
