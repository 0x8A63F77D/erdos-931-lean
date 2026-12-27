module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT1B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT1B0S12 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT1B0J23 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 11 fourthOpenT1B0S0 fourthOpenT1B0S12
theorem fourthOpenT1B0 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 23 (by decide +kernel) fourthOpenT1B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT1B0
theorem fourthOpenT1B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT1B1 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 4 (by decide +kernel) fourthOpenT1B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT1B1
theorem fourthOpenT1B2S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT1B2 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 11 (by decide +kernel) fourthOpenT1B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT1B2
theorem fourthOpenT1B3S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT1B3 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 1 (by decide +kernel) fourthOpenT1B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT1B3
theorem fourthOpenT1B4S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT1B4 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 4 (by decide +kernel) fourthOpenT1B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT1B4
theorem fourthOpenT1B5S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT1B5 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 1 (by decide +kernel) fourthOpenT1B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT1B5

end Conjectures.Erdos.P931.JetThirdCore
