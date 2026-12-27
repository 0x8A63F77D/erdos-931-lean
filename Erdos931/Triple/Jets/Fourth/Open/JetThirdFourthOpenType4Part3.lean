module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B3S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B3S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B3S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B3S36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B3J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 12 fourthOpenT4B3S0 fourthOpenT4B3S12
theorem fourthOpenT4B3J36 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 12 fourthOpenT4B3J24 fourthOpenT4B3S24
theorem fourthOpenT4B3J41 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 5 fourthOpenT4B3J36 fourthOpenT4B3S36
theorem fourthOpenT4B3 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 41 (by decide +kernel) fourthOpenT4B3J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B3
theorem fourthOpenT4B4S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B4S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B4S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B4J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 12 fourthOpenT4B4S0 fourthOpenT4B4S12
theorem fourthOpenT4B4J31 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 7 fourthOpenT4B4J24 fourthOpenT4B4S24
theorem fourthOpenT4B4 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 31 (by decide +kernel) fourthOpenT4B4J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B4

end Conjectures.Erdos.P931.JetThirdCore
