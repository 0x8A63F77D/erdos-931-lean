module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT8B0S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B0S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B0J16 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 4 secondOpenT8B0S0 secondOpenT8B0S12
theorem secondOpenT8B0 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 16 (by decide +kernel) secondOpenT8B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B0
theorem secondOpenT8B1S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B1 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 11 (by decide +kernel) secondOpenT8B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B1
theorem secondOpenT8B2S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B2 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 7 (by decide +kernel) secondOpenT8B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B2
theorem secondOpenT8B3S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B3 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 4 (by decide +kernel) secondOpenT8B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B3
theorem secondOpenT8B4S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B4 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 2 (by decide +kernel) secondOpenT8B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B4
theorem secondOpenT8B5S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B5 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 1 (by decide +kernel) secondOpenT8B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B5
theorem secondOpenT8B6S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B6 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 2 (by decide +kernel) secondOpenT8B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B6
theorem secondOpenT8B7S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT8B7 : blockCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 1 (by decide +kernel) secondOpenT8B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8B7

end Conjectures.Erdos.P931.JetThirdCore
