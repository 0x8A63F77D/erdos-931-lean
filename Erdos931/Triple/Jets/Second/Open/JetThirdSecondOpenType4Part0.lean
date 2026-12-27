module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B0S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B0S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B0S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B0S36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B0S48 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B0S60 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 60 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B0S72 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 72 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B0J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 12 secondOpenT4B0S0 secondOpenT4B0S12
theorem secondOpenT4B0J36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 12 secondOpenT4B0J24 secondOpenT4B0S24
theorem secondOpenT4B0J48 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 12 secondOpenT4B0J36 secondOpenT4B0S36
theorem secondOpenT4B0J60 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 12 secondOpenT4B0J48 secondOpenT4B0S48
theorem secondOpenT4B0J72 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 12 secondOpenT4B0J60 secondOpenT4B0S60
theorem secondOpenT4B0J83 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 11 secondOpenT4B0J72 secondOpenT4B0S72
theorem secondOpenT4B0 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 0 83 (by decide +kernel) secondOpenT4B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B0

end Conjectures.Erdos.P931.JetThirdCore
