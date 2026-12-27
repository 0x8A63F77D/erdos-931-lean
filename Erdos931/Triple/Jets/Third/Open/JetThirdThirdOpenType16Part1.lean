module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B1S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B1S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B1S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B1S48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 48 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B1J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 12 thirdOpenT16B1S0 thirdOpenT16B1S12
theorem thirdOpenT16B1J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 12 thirdOpenT16B1J24 thirdOpenT16B1S24
theorem thirdOpenT16B1J48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 12 thirdOpenT16B1J36 thirdOpenT16B1S36
theorem thirdOpenT16B1J53 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 53 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 5 thirdOpenT16B1J48 thirdOpenT16B1S48
theorem thirdOpenT16B1 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 1 53 (by decide +kernel) thirdOpenT16B1J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B1

end Conjectures.Erdos.P931.JetThirdCore
