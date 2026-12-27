module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B22S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B22S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B22S24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B22J24 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 12 secondOpenT4B22S0 secondOpenT4B22S12
theorem secondOpenT4B22J31 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 7 secondOpenT4B22J24 secondOpenT4B22S24
theorem secondOpenT4B22 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 31 (by decide +kernel) secondOpenT4B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B22
theorem secondOpenT4B23S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B23S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B23J23 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 11 secondOpenT4B23S0 secondOpenT4B23S12
theorem secondOpenT4B23 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 23 (by decide +kernel) secondOpenT4B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B23
theorem secondOpenT4B24S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B24S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B24J16 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 4 secondOpenT4B24S0 secondOpenT4B24S12
theorem secondOpenT4B24 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 16 (by decide +kernel) secondOpenT4B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B24
theorem secondOpenT4B25S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B25 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 11 (by decide +kernel) secondOpenT4B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B25

end Conjectures.Erdos.P931.JetThirdCore
