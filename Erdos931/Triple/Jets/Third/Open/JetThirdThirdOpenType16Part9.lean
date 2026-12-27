module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B30S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B30S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B30S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B30J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 12 thirdOpenT16B30S0 thirdOpenT16B30S12
theorem thirdOpenT16B30J31 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 7 thirdOpenT16B30J24 thirdOpenT16B30S24
theorem thirdOpenT16B30 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 31 (by decide +kernel) thirdOpenT16B30J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B30
theorem thirdOpenT16B31S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B31S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B31J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 11 thirdOpenT16B31S0 thirdOpenT16B31S12
theorem thirdOpenT16B31 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 23 (by decide +kernel) thirdOpenT16B31J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B31
theorem thirdOpenT16B32S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B32S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B32J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 4 thirdOpenT16B32S0 thirdOpenT16B32S12
theorem thirdOpenT16B32 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 16 (by decide +kernel) thirdOpenT16B32J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B32
theorem thirdOpenT16B33S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B33 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 11 (by decide +kernel) thirdOpenT16B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B33

end Conjectures.Erdos.P931.JetThirdCore
