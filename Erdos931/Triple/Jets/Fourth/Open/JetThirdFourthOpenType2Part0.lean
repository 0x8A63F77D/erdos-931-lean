module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT2B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT2B0 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 4 (by decide +kernel) fourthOpenT2B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT2B0
theorem fourthOpenT2B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT2B1 : blockCheck fourthOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 1 (by decide +kernel) fourthOpenT2B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT2B1

end Conjectures.Erdos.P931.JetThirdCore
