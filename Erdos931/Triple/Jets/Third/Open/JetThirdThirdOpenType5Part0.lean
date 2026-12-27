module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT5B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B0S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B0S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B0S36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B0J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 12 thirdOpenT5B0S0 thirdOpenT5B0S12
theorem thirdOpenT5B0J36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 12 thirdOpenT5B0J24 thirdOpenT5B0S24
theorem thirdOpenT5B0J41 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 5 thirdOpenT5B0J36 thirdOpenT5B0S36
theorem thirdOpenT5B0 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 41 (by decide +kernel) thirdOpenT5B0J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B0
theorem thirdOpenT5B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B1S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B1J23 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 11 thirdOpenT5B1S0 thirdOpenT5B1S12
theorem thirdOpenT5B1 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 23 (by decide +kernel) thirdOpenT5B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B1
theorem thirdOpenT5B2S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B2 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 11 (by decide +kernel) thirdOpenT5B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B2
theorem thirdOpenT5B3S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B3 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 4 (by decide +kernel) thirdOpenT5B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B3
theorem thirdOpenT5B4S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT5B4 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 1 (by decide +kernel) thirdOpenT5B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5B4

end Conjectures.Erdos.P931.JetThirdCore
