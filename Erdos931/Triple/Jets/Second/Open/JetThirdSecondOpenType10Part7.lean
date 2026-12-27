module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B17S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B17S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B17S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B17S36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B17J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 12 secondOpenT10B17S0 secondOpenT10B17S12
theorem secondOpenT10B17J36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 12 secondOpenT10B17J24 secondOpenT10B17S24
theorem secondOpenT10B17J41 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 5 secondOpenT10B17J36 secondOpenT10B17S36
theorem secondOpenT10B17 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 41 (by decide +kernel) secondOpenT10B17J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B17
theorem secondOpenT10B18S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B18S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B18J23 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 11 secondOpenT10B18S0 secondOpenT10B18S12
theorem secondOpenT10B18 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 23 (by decide +kernel) secondOpenT10B18J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B18
theorem secondOpenT10B19S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B19 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 11 (by decide +kernel) secondOpenT10B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B19
theorem secondOpenT10B20S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B20 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 4 (by decide +kernel) secondOpenT10B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B20
theorem secondOpenT10B21S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B21 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 1 (by decide +kernel) secondOpenT10B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B21

end Conjectures.Erdos.P931.JetThirdCore
