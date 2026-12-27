module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B1S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B1S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B1S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B1S36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B1S48 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 48 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B1S60 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 60 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B1J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 12 secondOpenT4B1S0 secondOpenT4B1S12
theorem secondOpenT4B1J36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 12 secondOpenT4B1J24 secondOpenT4B1S24
theorem secondOpenT4B1J48 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 12 secondOpenT4B1J36 secondOpenT4B1S36
theorem secondOpenT4B1J60 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 12 secondOpenT4B1J48 secondOpenT4B1S48
theorem secondOpenT4B1J67 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 67 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 7 secondOpenT4B1J60 secondOpenT4B1S60
theorem secondOpenT4B1 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 67 (by decide +kernel) secondOpenT4B1J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B1

end Conjectures.Erdos.P931.JetThirdCore
