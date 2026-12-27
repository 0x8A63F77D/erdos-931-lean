module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT24B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT24B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 4 (by decide +kernel) fourthOpenT24B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT24B0
theorem fourthOpenT24B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT24B1 : blockCheck fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 2 (by decide +kernel) fourthOpenT24B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT24B1
theorem fourthOpenT24B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT24B2 : blockCheck fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 1 (by decide +kernel) fourthOpenT24B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT24B2

end Conjectures.Erdos.P931.JetThirdCore
