module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT7B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT7B0 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 4 (by decide +kernel) fourthOpenT7B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT7B0
theorem fourthOpenT7B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT7B1 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 1 (by decide +kernel) fourthOpenT7B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT7B1

end Conjectures.Erdos.P931.JetThirdCore
