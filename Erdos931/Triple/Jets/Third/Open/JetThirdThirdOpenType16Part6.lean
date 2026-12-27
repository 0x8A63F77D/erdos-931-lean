module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B14S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B14S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B14J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 11 thirdOpenT16B14S0 thirdOpenT16B14S12
theorem thirdOpenT16B14 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 23 (by decide +kernel) thirdOpenT16B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B14
theorem thirdOpenT16B15S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B15S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B15J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 4 thirdOpenT16B15S0 thirdOpenT16B15S12
theorem thirdOpenT16B15 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 16 (by decide +kernel) thirdOpenT16B15J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B15
theorem thirdOpenT16B16S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B16 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 11 (by decide +kernel) thirdOpenT16B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B16
theorem thirdOpenT16B17S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B17 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 7 (by decide +kernel) thirdOpenT16B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B17
theorem thirdOpenT16B18S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B18 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 4 (by decide +kernel) thirdOpenT16B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B18
theorem thirdOpenT16B19S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B19 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 2 (by decide +kernel) thirdOpenT16B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B19
theorem thirdOpenT16B20S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B20 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 1 (by decide +kernel) thirdOpenT16B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B20

end Conjectures.Erdos.P931.JetThirdCore
