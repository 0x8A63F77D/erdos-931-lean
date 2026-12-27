module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B13S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B13S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B13S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B13S36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B13J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 12 thirdOpenT4B13S0 thirdOpenT4B13S12
theorem thirdOpenT4B13J36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 12 thirdOpenT4B13J24 thirdOpenT4B13S24
theorem thirdOpenT4B13J41 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 5 thirdOpenT4B13J36 thirdOpenT4B13S36
theorem thirdOpenT4B13 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 41 (by decide +kernel) thirdOpenT4B13J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B13
theorem thirdOpenT4B14S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B14S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B14S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B14J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 12 thirdOpenT4B14S0 thirdOpenT4B14S12
theorem thirdOpenT4B14J31 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 7 thirdOpenT4B14J24 thirdOpenT4B14S24
theorem thirdOpenT4B14 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 31 (by decide +kernel) thirdOpenT4B14J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B14

end Conjectures.Erdos.P931.JetThirdCore
