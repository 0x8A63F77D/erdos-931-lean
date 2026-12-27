module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B1S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B1S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B1S36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B1S48 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 48 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B1S60 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 60 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B1J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 12 thirdOpenT4B1S0 thirdOpenT4B1S12
theorem thirdOpenT4B1J36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 12 thirdOpenT4B1J24 thirdOpenT4B1S24
theorem thirdOpenT4B1J48 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 12 thirdOpenT4B1J36 thirdOpenT4B1S36
theorem thirdOpenT4B1J60 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 12 thirdOpenT4B1J48 thirdOpenT4B1S48
theorem thirdOpenT4B1J67 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 67 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 7 thirdOpenT4B1J60 thirdOpenT4B1S60
theorem thirdOpenT4B1 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 67 (by decide +kernel) thirdOpenT4B1J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B1

end Conjectures.Erdos.P931.JetThirdCore
