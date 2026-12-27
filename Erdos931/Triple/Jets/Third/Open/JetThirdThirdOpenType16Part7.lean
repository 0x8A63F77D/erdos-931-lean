module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B21S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B21S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B21S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B21S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B21J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 12 thirdOpenT16B21S0 thirdOpenT16B21S12
theorem thirdOpenT16B21J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 12 thirdOpenT16B21J24 thirdOpenT16B21S24
theorem thirdOpenT16B21J41 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 5 thirdOpenT16B21J36 thirdOpenT16B21S36
theorem thirdOpenT16B21 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 41 (by decide +kernel) thirdOpenT16B21J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B21
theorem thirdOpenT16B22S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B22S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B22S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B22J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 12 thirdOpenT16B22S0 thirdOpenT16B22S12
theorem thirdOpenT16B22J31 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 7 thirdOpenT16B22J24 thirdOpenT16B22S24
theorem thirdOpenT16B22 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 31 (by decide +kernel) thirdOpenT16B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B22

end Conjectures.Erdos.P931.JetThirdCore
