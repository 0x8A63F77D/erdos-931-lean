module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B22S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B22S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B22S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B22J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 12 thirdOpenT4B22S0 thirdOpenT4B22S12
theorem thirdOpenT4B22J31 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 7 thirdOpenT4B22J24 thirdOpenT4B22S24
theorem thirdOpenT4B22 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 31 (by decide +kernel) thirdOpenT4B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B22
theorem thirdOpenT4B23S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B23S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B23J23 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 11 thirdOpenT4B23S0 thirdOpenT4B23S12
theorem thirdOpenT4B23 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 23 (by decide +kernel) thirdOpenT4B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B23
theorem thirdOpenT4B24S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B24S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B24J16 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 4 thirdOpenT4B24S0 thirdOpenT4B24S12
theorem thirdOpenT4B24 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 16 (by decide +kernel) thirdOpenT4B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B24
theorem thirdOpenT4B25S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B25 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 11 (by decide +kernel) thirdOpenT4B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B25

end Conjectures.Erdos.P931.JetThirdCore
