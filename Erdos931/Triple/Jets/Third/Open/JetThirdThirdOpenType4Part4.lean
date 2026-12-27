module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B5S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B5S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B5J23 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 11 thirdOpenT4B5S0 thirdOpenT4B5S12
theorem thirdOpenT4B5 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 23 (by decide +kernel) thirdOpenT4B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B5
theorem thirdOpenT4B6S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B6S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B6J16 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 4 thirdOpenT4B6S0 thirdOpenT4B6S12
theorem thirdOpenT4B6 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 16 (by decide +kernel) thirdOpenT4B6J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B6
theorem thirdOpenT4B7S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B7 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 11 (by decide +kernel) thirdOpenT4B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B7
theorem thirdOpenT4B8S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B8 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 7 (by decide +kernel) thirdOpenT4B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B8
theorem thirdOpenT4B9S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B9 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 4 (by decide +kernel) thirdOpenT4B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B9
theorem thirdOpenT4B10S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B10 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 2 (by decide +kernel) thirdOpenT4B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B10
theorem thirdOpenT4B11S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B11 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 1 (by decide +kernel) thirdOpenT4B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B11

end Conjectures.Erdos.P931.JetThirdCore
