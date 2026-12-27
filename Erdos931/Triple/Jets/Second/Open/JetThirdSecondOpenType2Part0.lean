module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT2B0S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT2B0 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 4 (by decide +kernel) secondOpenT2B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT2B0
theorem secondOpenT2B1S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT2B1 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 1 (by decide +kernel) secondOpenT2B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT2B1

end Conjectures.Erdos.P931.JetThirdCore
