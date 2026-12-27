module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B15S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B15S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B15J23 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 11 secondOpenT4B15S0 secondOpenT4B15S12
theorem secondOpenT4B15 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 23 (by decide +kernel) secondOpenT4B15J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B15
theorem secondOpenT4B16S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B16S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B16J16 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 4 secondOpenT4B16S0 secondOpenT4B16S12
theorem secondOpenT4B16 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 16 (by decide +kernel) secondOpenT4B16J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B16
theorem secondOpenT4B17S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B17 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 11 (by decide +kernel) secondOpenT4B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B17
theorem secondOpenT4B18S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B18 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 7 (by decide +kernel) secondOpenT4B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B18
theorem secondOpenT4B19S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B19 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 4 (by decide +kernel) secondOpenT4B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B19
theorem secondOpenT4B20S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B20 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 2 (by decide +kernel) secondOpenT4B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B20
theorem secondOpenT4B21S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B21 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 1 (by decide +kernel) secondOpenT4B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B21

end Conjectures.Erdos.P931.JetThirdCore
