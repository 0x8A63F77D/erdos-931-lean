module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT6B0S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT6B0S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT6B0J16 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 4 secondOpenT6B0S0 secondOpenT6B0S12
theorem secondOpenT6B0 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 16 (by decide +kernel) secondOpenT6B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT6B0
theorem secondOpenT6B1S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT6B1 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 4 (by decide +kernel) secondOpenT6B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT6B1
theorem secondOpenT6B2S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT6B2 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 7 (by decide +kernel) secondOpenT6B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT6B2
theorem secondOpenT6B3S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT6B3 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 1 (by decide +kernel) secondOpenT6B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT6B3
theorem secondOpenT6B4S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT6B4 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 2 (by decide +kernel) secondOpenT6B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT6B4

end Conjectures.Erdos.P931.JetThirdCore
