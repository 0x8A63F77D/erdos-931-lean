module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B0S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B0S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B0S36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B0S48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B0S60 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 60 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B0S72 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 72 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B0J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 12 fourthOpenT4B0S0 fourthOpenT4B0S12
theorem fourthOpenT4B0J36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 12 fourthOpenT4B0J24 fourthOpenT4B0S24
theorem fourthOpenT4B0J48 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 12 fourthOpenT4B0J36 fourthOpenT4B0S36
theorem fourthOpenT4B0J60 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 12 fourthOpenT4B0J48 fourthOpenT4B0S48
theorem fourthOpenT4B0J72 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 12 fourthOpenT4B0J60 fourthOpenT4B0S60
theorem fourthOpenT4B0J83 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 11 fourthOpenT4B0J72 fourthOpenT4B0S72
theorem fourthOpenT4B0 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 83 (by decide +kernel) fourthOpenT4B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B0

end Conjectures.Erdos.P931.JetThirdCore
