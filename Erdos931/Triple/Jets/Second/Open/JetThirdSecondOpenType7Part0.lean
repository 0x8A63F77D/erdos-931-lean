module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT7B0S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 0 4 = true := by decide +kernel
theorem secondOpenT7B0 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 4 (by decide +kernel) secondOpenT7B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT7B0
theorem secondOpenT7B1S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 0 1 = true := by decide +kernel
theorem secondOpenT7B1 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 1 (by decide +kernel) secondOpenT7B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT7B1

end Conjectures.Erdos.P931.JetThirdCore
