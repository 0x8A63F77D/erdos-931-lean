module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B12S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B12S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B12S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B12S36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B12S48 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B12J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 12 secondOpenT4B12S0 secondOpenT4B12S12
theorem secondOpenT4B12J36 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 12 secondOpenT4B12J24 secondOpenT4B12S24
theorem secondOpenT4B12J48 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 12 secondOpenT4B12J36 secondOpenT4B12S36
theorem secondOpenT4B12J53 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 5 secondOpenT4B12J48 secondOpenT4B12S48
theorem secondOpenT4B12 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 53 (by decide +kernel) secondOpenT4B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B12

end Conjectures.Erdos.P931.JetThirdCore
