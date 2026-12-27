module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT5B0S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B0S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B0S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B0S36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B0J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 12 secondOpenT5B0S0 secondOpenT5B0S12
theorem secondOpenT5B0J36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 12 secondOpenT5B0J24 secondOpenT5B0S24
theorem secondOpenT5B0J41 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 5 secondOpenT5B0J36 secondOpenT5B0S36
theorem secondOpenT5B0 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 41 (by decide +kernel) secondOpenT5B0J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B0
theorem secondOpenT5B1S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B1S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B1J23 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 11 secondOpenT5B1S0 secondOpenT5B1S12
theorem secondOpenT5B1 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 23 (by decide +kernel) secondOpenT5B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B1
theorem secondOpenT5B2S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B2 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 11 (by decide +kernel) secondOpenT5B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B2
theorem secondOpenT5B3S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B3 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 4 (by decide +kernel) secondOpenT5B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B3
theorem secondOpenT5B4S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B4 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 1 (by decide +kernel) secondOpenT5B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B4

end Conjectures.Erdos.P931.JetThirdCore
