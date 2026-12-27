module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT1B0S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT1B0S12 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT1B0J23 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 11 secondOpenT1B0S0 secondOpenT1B0S12
theorem secondOpenT1B0 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 23 (by decide +kernel) secondOpenT1B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT1B0
theorem secondOpenT1B1S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT1B1 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 4 (by decide +kernel) secondOpenT1B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT1B1
theorem secondOpenT1B2S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT1B2 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 11 (by decide +kernel) secondOpenT1B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT1B2
theorem secondOpenT1B3S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT1B3 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 1 (by decide +kernel) secondOpenT1B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT1B3
theorem secondOpenT1B4S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT1B4 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 4 (by decide +kernel) secondOpenT1B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT1B4
theorem secondOpenT1B5S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT1B5 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 1 (by decide +kernel) secondOpenT1B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT1B5

end Conjectures.Erdos.P931.JetThirdCore
