module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B2S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B2S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B2S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B2S36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B2S48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 48 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B2J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 12 fourthOpenT4B2S0 fourthOpenT4B2S12
theorem fourthOpenT4B2J36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 12 fourthOpenT4B2J24 fourthOpenT4B2S24
theorem fourthOpenT4B2J48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 12 fourthOpenT4B2J36 fourthOpenT4B2S36
theorem fourthOpenT4B2J53 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 53 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 5 fourthOpenT4B2J48 fourthOpenT4B2S48
theorem fourthOpenT4B2 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 53 (by decide +kernel) fourthOpenT4B2J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B2

end Conjectures.Erdos.P931.JetThirdCore
