module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B1S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B1S24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B1S36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 36 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B1S48 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 48 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B1J24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 12 12 fourthOpenT10B1S0 fourthOpenT10B1S12
theorem fourthOpenT10B1J36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 24 12 fourthOpenT10B1J24 fourthOpenT10B1S24
theorem fourthOpenT10B1J48 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 36 12 fourthOpenT10B1J36 fourthOpenT10B1S36
theorem fourthOpenT10B1J53 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 53 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 48 5 fourthOpenT10B1J48 fourthOpenT10B1S48
theorem fourthOpenT10B1 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 53 (by decide +kernel) fourthOpenT10B1J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B1

end Conjectures.Erdos.P931.JetThirdCore
