module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT0B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B0S12 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B0S24 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B0S36 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B0J24 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 12 12 fourthOpenT0B0S0 fourthOpenT0B0S12
theorem fourthOpenT0B0J36 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 24 12 fourthOpenT0B0J24 fourthOpenT0B0S24
theorem fourthOpenT0B0J41 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 36 5 fourthOpenT0B0J36 fourthOpenT0B0S36
theorem fourthOpenT0B0 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 41 (by decide +kernel) fourthOpenT0B0J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT0B0
theorem fourthOpenT0B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B1S12 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B1J23 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 11 fourthOpenT0B1S0 fourthOpenT0B1S12
theorem fourthOpenT0B1 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 23 (by decide +kernel) fourthOpenT0B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT0B1
theorem fourthOpenT0B2S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B2 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 11 (by decide +kernel) fourthOpenT0B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT0B2
theorem fourthOpenT0B3S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B3 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 4 (by decide +kernel) fourthOpenT0B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT0B3
theorem fourthOpenT0B4S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT0B4 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 1 (by decide +kernel) fourthOpenT0B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT0B4

end Conjectures.Erdos.P931.JetThirdCore
