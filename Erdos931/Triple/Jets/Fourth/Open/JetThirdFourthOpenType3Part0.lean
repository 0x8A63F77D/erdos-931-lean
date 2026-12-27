module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT3B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT3B0 : blockCheck fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 11 (by decide +kernel) fourthOpenT3B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT3B0
theorem fourthOpenT3B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT3B1 : blockCheck fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 4 (by decide +kernel) fourthOpenT3B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT3B1
theorem fourthOpenT3B2S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT3B2 : blockCheck fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 1 (by decide +kernel) fourthOpenT3B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT3B2
theorem fourthOpenT3B3S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT3B3 : blockCheck fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 1 (by decide +kernel) fourthOpenT3B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT3B3

end Conjectures.Erdos.P931.JetThirdCore
