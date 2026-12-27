module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT9B0S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT9B0 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 4 (by decide +kernel) fourthOpenT9B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT9B0
theorem fourthOpenT9B1S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT9B1 : blockCheck fourthOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 1 (by decide +kernel) fourthOpenT9B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT9B1

end Conjectures.Erdos.P931.JetThirdCore
