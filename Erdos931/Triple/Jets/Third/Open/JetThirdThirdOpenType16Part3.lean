module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B4S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B4S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B4J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 11 thirdOpenT16B4S0 thirdOpenT16B4S12
theorem thirdOpenT16B4 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 23 (by decide +kernel) thirdOpenT16B4J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B4
theorem thirdOpenT16B5S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B5S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B5J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 4 thirdOpenT16B5S0 thirdOpenT16B5S12
theorem thirdOpenT16B5 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 16 (by decide +kernel) thirdOpenT16B5J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B5
theorem thirdOpenT16B6S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B6 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 11 (by decide +kernel) thirdOpenT16B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B6
theorem thirdOpenT16B7S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B7 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 7 (by decide +kernel) thirdOpenT16B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B7
theorem thirdOpenT16B8S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B8 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 4 (by decide +kernel) thirdOpenT16B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B8
theorem thirdOpenT16B9S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B9 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 2 (by decide +kernel) thirdOpenT16B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B9
theorem thirdOpenT16B10S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B10 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 1 (by decide +kernel) thirdOpenT16B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B10

end Conjectures.Erdos.P931.JetThirdCore
