module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B6S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B6S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B6S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B6S36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B6S48 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 48 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B6S60 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 60 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B6J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 12 thirdOpenT10B6S0 thirdOpenT10B6S12
theorem thirdOpenT10B6J36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 12 thirdOpenT10B6J24 thirdOpenT10B6S24
theorem thirdOpenT10B6J48 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 12 thirdOpenT10B6J36 thirdOpenT10B6S36
theorem thirdOpenT10B6J60 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 12 thirdOpenT10B6J48 thirdOpenT10B6S48
theorem thirdOpenT10B6J67 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 67 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 7 thirdOpenT10B6J60 thirdOpenT10B6S60
theorem thirdOpenT10B6 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 67 (by decide +kernel) thirdOpenT10B6J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B6

end Conjectures.Erdos.P931.JetThirdCore
