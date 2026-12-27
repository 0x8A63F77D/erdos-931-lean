module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B1S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B1S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B1S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B1S48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 48 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B1J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 12 fourthOpenT16B1S0 fourthOpenT16B1S12
theorem fourthOpenT16B1J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 12 fourthOpenT16B1J24 fourthOpenT16B1S24
theorem fourthOpenT16B1J48 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 12 fourthOpenT16B1J36 fourthOpenT16B1S36
theorem fourthOpenT16B1J53 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 53 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 5 fourthOpenT16B1J48 fourthOpenT16B1S48
theorem fourthOpenT16B1 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 53 (by decide +kernel) fourthOpenT16B1J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B1

end Conjectures.Erdos.P931.JetThirdCore
