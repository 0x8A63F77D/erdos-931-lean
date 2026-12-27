module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT8B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B0S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B0J16 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 4 fourthOpenT8B0S0 fourthOpenT8B0S12
theorem fourthOpenT8B0 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 16 (by decide +kernel) fourthOpenT8B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B0
theorem fourthOpenT8B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B1 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 11 (by decide +kernel) fourthOpenT8B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B1
theorem fourthOpenT8B2S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B2 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 7 (by decide +kernel) fourthOpenT8B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B2
theorem fourthOpenT8B3S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B3 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 4 (by decide +kernel) fourthOpenT8B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B3
theorem fourthOpenT8B4S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B4 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 2 (by decide +kernel) fourthOpenT8B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B4
theorem fourthOpenT8B5S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B5 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 1 (by decide +kernel) fourthOpenT8B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B5
theorem fourthOpenT8B6S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B6 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 2 (by decide +kernel) fourthOpenT8B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B6
theorem fourthOpenT8B7S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT8B7 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 1 (by decide +kernel) fourthOpenT8B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8B7

end Conjectures.Erdos.P931.JetThirdCore
