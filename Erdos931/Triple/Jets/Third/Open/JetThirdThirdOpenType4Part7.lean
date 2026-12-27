module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B15S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B15S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B15J23 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 11 thirdOpenT4B15S0 thirdOpenT4B15S12
theorem thirdOpenT4B15 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 23 (by decide +kernel) thirdOpenT4B15J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B15
theorem thirdOpenT4B16S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B16S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B16J16 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 4 thirdOpenT4B16S0 thirdOpenT4B16S12
theorem thirdOpenT4B16 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 16 (by decide +kernel) thirdOpenT4B16J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B16
theorem thirdOpenT4B17S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B17 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 11 (by decide +kernel) thirdOpenT4B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B17
theorem thirdOpenT4B18S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B18 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 7 (by decide +kernel) thirdOpenT4B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B18
theorem thirdOpenT4B19S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B19 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 4 (by decide +kernel) thirdOpenT4B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B19
theorem thirdOpenT4B20S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B20 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 2 (by decide +kernel) thirdOpenT4B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B20
theorem thirdOpenT4B21S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B21 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 1 (by decide +kernel) thirdOpenT4B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B21

end Conjectures.Erdos.P931.JetThirdCore
