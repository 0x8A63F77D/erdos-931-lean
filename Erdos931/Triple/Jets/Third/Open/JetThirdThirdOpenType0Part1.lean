module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT0B5S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B5S12 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B5J23 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 11 thirdOpenT0B5S0 thirdOpenT0B5S12
theorem thirdOpenT0B5 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 23 (by decide +kernel) thirdOpenT0B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B5
theorem thirdOpenT0B6S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B6 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 11 (by decide +kernel) thirdOpenT0B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B6
theorem thirdOpenT0B7S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B7 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 4 (by decide +kernel) thirdOpenT0B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B7
theorem thirdOpenT0B8S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B8 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 1 (by decide +kernel) thirdOpenT0B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B8
theorem thirdOpenT0B9S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B9 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 11 (by decide +kernel) thirdOpenT0B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B9
theorem thirdOpenT0B10S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B10 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 4 (by decide +kernel) thirdOpenT0B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B10
theorem thirdOpenT0B11S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B11 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 1 (by decide +kernel) thirdOpenT0B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B11
theorem thirdOpenT0B12S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B12 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 4 (by decide +kernel) thirdOpenT0B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B12
theorem thirdOpenT0B13S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B13 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 1 (by decide +kernel) thirdOpenT0B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B13
theorem thirdOpenT0B14S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B14 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 1 (by decide +kernel) thirdOpenT0B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B14

end Conjectures.Erdos.P931.JetThirdCore
