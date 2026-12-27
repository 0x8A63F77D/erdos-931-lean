module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT8B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B0S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B0J16 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 4 thirdOpenT8B0S0 thirdOpenT8B0S12
theorem thirdOpenT8B0 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 16 (by decide +kernel) thirdOpenT8B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B0
theorem thirdOpenT8B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B1 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 11 (by decide +kernel) thirdOpenT8B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B1
theorem thirdOpenT8B2S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B2 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 7 (by decide +kernel) thirdOpenT8B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B2
theorem thirdOpenT8B3S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B3 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 4 (by decide +kernel) thirdOpenT8B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B3
theorem thirdOpenT8B4S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B4 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 2 (by decide +kernel) thirdOpenT8B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B4
theorem thirdOpenT8B5S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B5 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 1 (by decide +kernel) thirdOpenT8B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B5
theorem thirdOpenT8B6S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B6 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 2 (by decide +kernel) thirdOpenT8B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B6
theorem thirdOpenT8B7S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT8B7 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 1 (by decide +kernel) thirdOpenT8B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8B7

end Conjectures.Erdos.P931.JetThirdCore
