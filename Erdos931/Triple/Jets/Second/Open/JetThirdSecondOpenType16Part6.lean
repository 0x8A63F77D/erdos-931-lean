module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B14S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B14S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B14J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 11 secondOpenT16B14S0 secondOpenT16B14S12
theorem secondOpenT16B14 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 23 (by decide +kernel) secondOpenT16B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B14
theorem secondOpenT16B15S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B15S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B15J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 4 secondOpenT16B15S0 secondOpenT16B15S12
theorem secondOpenT16B15 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 16 (by decide +kernel) secondOpenT16B15J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B15
theorem secondOpenT16B16S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B16 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 11 (by decide +kernel) secondOpenT16B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B16
theorem secondOpenT16B17S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B17 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 7 (by decide +kernel) secondOpenT16B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B17
theorem secondOpenT16B18S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B18 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 4 (by decide +kernel) secondOpenT16B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B18
theorem secondOpenT16B19S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B19 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 2 (by decide +kernel) secondOpenT16B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B19
theorem secondOpenT16B20S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B20 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 1 (by decide +kernel) secondOpenT16B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B20

end Conjectures.Erdos.P931.JetThirdCore
