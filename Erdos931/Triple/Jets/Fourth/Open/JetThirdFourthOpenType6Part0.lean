module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT6B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT6B0S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT6B0J16 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 4 fourthOpenT6B0S0 fourthOpenT6B0S12
theorem fourthOpenT6B0 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 16 (by decide +kernel) fourthOpenT6B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT6B0
theorem fourthOpenT6B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT6B1 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 4 (by decide +kernel) fourthOpenT6B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT6B1
theorem fourthOpenT6B2S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT6B2 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 7 (by decide +kernel) fourthOpenT6B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT6B2
theorem fourthOpenT6B3S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT6B3 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 1 (by decide +kernel) fourthOpenT6B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT6B3
theorem fourthOpenT6B4S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT6B4 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 2 (by decide +kernel) fourthOpenT6B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT6B4

end Conjectures.Erdos.P931.JetThirdCore
