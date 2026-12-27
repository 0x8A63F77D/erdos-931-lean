module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT3B0S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT3B0 : blockCheck secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 11 (by decide +kernel) secondOpenT3B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT3B0
theorem secondOpenT3B1S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT3B1 : blockCheck secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 4 (by decide +kernel) secondOpenT3B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT3B1
theorem secondOpenT3B2S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT3B2 : blockCheck secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 1 (by decide +kernel) secondOpenT3B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT3B2
theorem secondOpenT3B3S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT3B3 : blockCheck secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 1 (by decide +kernel) secondOpenT3B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT3B3

end Conjectures.Erdos.P931.JetThirdCore
