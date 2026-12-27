module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT9B0S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT9B0 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 4 (by decide +kernel) secondOpenT9B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT9B0
theorem secondOpenT9B1S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT9B1 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 1 (by decide +kernel) secondOpenT9B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT9B1

end Conjectures.Erdos.P931.JetThirdCore
