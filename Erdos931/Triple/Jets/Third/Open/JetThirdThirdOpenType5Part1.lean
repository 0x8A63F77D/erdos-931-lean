module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT5B5S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B5S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B5J23 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 11 thirdOpenT5B5S0 thirdOpenT5B5S12
theorem thirdOpenT5B5 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 23 (by decide +kernel) thirdOpenT5B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B5
theorem thirdOpenT5B6S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B6 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 11 (by decide +kernel) thirdOpenT5B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B6
theorem thirdOpenT5B7S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B7 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 4 (by decide +kernel) thirdOpenT5B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B7
theorem thirdOpenT5B8S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B8 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 1 (by decide +kernel) thirdOpenT5B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B8
theorem thirdOpenT5B9S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B9 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 11 (by decide +kernel) thirdOpenT5B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B9
theorem thirdOpenT5B10S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B10 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 4 (by decide +kernel) thirdOpenT5B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B10
theorem thirdOpenT5B11S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B11 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 1 (by decide +kernel) thirdOpenT5B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B11
theorem thirdOpenT5B12S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B12 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 4 (by decide +kernel) thirdOpenT5B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B12
theorem thirdOpenT5B13S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B13 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 1 (by decide +kernel) thirdOpenT5B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B13
theorem thirdOpenT5B14S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B14 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 1 (by decide +kernel) thirdOpenT5B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B14

end Conjectures.Erdos.P931.JetThirdCore
