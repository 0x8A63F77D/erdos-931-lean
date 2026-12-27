module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B11S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B11S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B11S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B11S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B11S48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B11J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 12 thirdOpenT16B11S0 thirdOpenT16B11S12
theorem thirdOpenT16B11J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 12 thirdOpenT16B11J24 thirdOpenT16B11S24
theorem thirdOpenT16B11J48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 12 thirdOpenT16B11J36 thirdOpenT16B11S36
theorem thirdOpenT16B11J53 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 5 thirdOpenT16B11J48 thirdOpenT16B11S48
theorem thirdOpenT16B11 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 53 (by decide +kernel) thirdOpenT16B11J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B11

end Conjectures.Erdos.P931.JetThirdCore
