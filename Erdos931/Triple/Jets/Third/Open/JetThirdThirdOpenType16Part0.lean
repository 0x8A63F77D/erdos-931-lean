module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B0S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B0S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B0S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B0S48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B0S60 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 60 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B0J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 12 thirdOpenT16B0S0 thirdOpenT16B0S12
theorem thirdOpenT16B0J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 12 thirdOpenT16B0J24 thirdOpenT16B0S24
theorem thirdOpenT16B0J48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 12 thirdOpenT16B0J36 thirdOpenT16B0S36
theorem thirdOpenT16B0J60 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 12 thirdOpenT16B0J48 thirdOpenT16B0S48
theorem thirdOpenT16B0J67 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 67 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 7 thirdOpenT16B0J60 thirdOpenT16B0S60
theorem thirdOpenT16B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 67 (by decide +kernel) thirdOpenT16B0J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B0

end Conjectures.Erdos.P931.JetThirdCore
