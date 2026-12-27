module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B12S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B12S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B12S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B12S36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B12S48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B12J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 12 fourthOpenT4B12S0 fourthOpenT4B12S12
theorem fourthOpenT4B12J36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 12 fourthOpenT4B12J24 fourthOpenT4B12S24
theorem fourthOpenT4B12J48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 12 fourthOpenT4B12J36 fourthOpenT4B12S36
theorem fourthOpenT4B12J53 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 5 fourthOpenT4B12J48 fourthOpenT4B12S48
theorem fourthOpenT4B12 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 53 (by decide +kernel) fourthOpenT4B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B12

end Conjectures.Erdos.P931.JetThirdCore
