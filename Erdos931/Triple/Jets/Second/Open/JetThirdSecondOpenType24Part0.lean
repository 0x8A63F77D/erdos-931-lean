module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT24B0S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT24B0 : blockCheck secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 4 (by decide +kernel) secondOpenT24B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT24B0
theorem secondOpenT24B1S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT24B1 : blockCheck secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 2 (by decide +kernel) secondOpenT24B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT24B1
theorem secondOpenT24B2S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT24B2 : blockCheck secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 1 (by decide +kernel) secondOpenT24B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT24B2

end Conjectures.Erdos.P931.JetThirdCore
