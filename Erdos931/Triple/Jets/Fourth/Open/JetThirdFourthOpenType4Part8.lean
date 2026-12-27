module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B22S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B22S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B22S24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B22J24 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 12 fourthOpenT4B22S0 fourthOpenT4B22S12
theorem fourthOpenT4B22J31 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 7 fourthOpenT4B22J24 fourthOpenT4B22S24
theorem fourthOpenT4B22 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 31 (by decide +kernel) fourthOpenT4B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B22
theorem fourthOpenT4B23S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B23S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B23J23 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 11 fourthOpenT4B23S0 fourthOpenT4B23S12
theorem fourthOpenT4B23 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 23 (by decide +kernel) fourthOpenT4B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B23
theorem fourthOpenT4B24S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B24S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B24J16 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 4 fourthOpenT4B24S0 fourthOpenT4B24S12
theorem fourthOpenT4B24 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 16 (by decide +kernel) fourthOpenT4B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B24
theorem fourthOpenT4B25S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B25 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 11 (by decide +kernel) fourthOpenT4B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B25

end Conjectures.Erdos.P931.JetThirdCore
