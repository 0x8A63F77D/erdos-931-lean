module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B2S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B2S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B2S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B2J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 12 thirdOpenT16B2S0 thirdOpenT16B2S12
theorem thirdOpenT16B2J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 12 thirdOpenT16B2J24 thirdOpenT16B2S24
theorem thirdOpenT16B2J41 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 5 thirdOpenT16B2J36 thirdOpenT16B2S36
theorem thirdOpenT16B2 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 41 (by decide +kernel) thirdOpenT16B2J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B2
theorem thirdOpenT16B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B3S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B3S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B3J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 12 thirdOpenT16B3S0 thirdOpenT16B3S12
theorem thirdOpenT16B3J31 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 7 thirdOpenT16B3J24 thirdOpenT16B3S24
theorem thirdOpenT16B3 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 31 (by decide +kernel) thirdOpenT16B3J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B3

end Conjectures.Erdos.P931.JetThirdCore
