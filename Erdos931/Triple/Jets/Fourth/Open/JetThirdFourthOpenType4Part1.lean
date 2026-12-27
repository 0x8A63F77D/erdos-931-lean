module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B1S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B1S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B1S36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B1S48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 48 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B1S60 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 60 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B1J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 12 fourthOpenT4B1S0 fourthOpenT4B1S12
theorem fourthOpenT4B1J36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 12 fourthOpenT4B1J24 fourthOpenT4B1S24
theorem fourthOpenT4B1J48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 12 fourthOpenT4B1J36 fourthOpenT4B1S36
theorem fourthOpenT4B1J60 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 12 fourthOpenT4B1J48 fourthOpenT4B1S48
theorem fourthOpenT4B1J67 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 67 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 7 fourthOpenT4B1J60 fourthOpenT4B1S60
theorem fourthOpenT4B1 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 67 (by decide +kernel) fourthOpenT4B1J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B1

end Conjectures.Erdos.P931.JetThirdCore
