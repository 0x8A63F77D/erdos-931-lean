module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B12S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B12S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B12S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B12S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B12J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 12 thirdOpenT16B12S0 thirdOpenT16B12S12
theorem thirdOpenT16B12J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 12 thirdOpenT16B12J24 thirdOpenT16B12S24
theorem thirdOpenT16B12J41 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 5 thirdOpenT16B12J36 thirdOpenT16B12S36
theorem thirdOpenT16B12 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 41 (by decide +kernel) thirdOpenT16B12J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B12
theorem thirdOpenT16B13S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B13S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B13S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B13J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 12 thirdOpenT16B13S0 thirdOpenT16B13S12
theorem thirdOpenT16B13J31 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 7 thirdOpenT16B13J24 thirdOpenT16B13S24
theorem thirdOpenT16B13 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 31 (by decide +kernel) thirdOpenT16B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B13

end Conjectures.Erdos.P931.JetThirdCore
