module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT0B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B0S12 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B0S24 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B0S36 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B0J24 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 12 12 thirdOpenT0B0S0 thirdOpenT0B0S12
theorem thirdOpenT0B0J36 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 24 12 thirdOpenT0B0J24 thirdOpenT0B0S24
theorem thirdOpenT0B0J41 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 0 36 5 thirdOpenT0B0J36 thirdOpenT0B0S36
theorem thirdOpenT0B0 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 0 41 (by decide +kernel) thirdOpenT0B0J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B0
theorem thirdOpenT0B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B1S12 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B1J23 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 11 thirdOpenT0B1S0 thirdOpenT0B1S12
theorem thirdOpenT0B1 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 23 (by decide +kernel) thirdOpenT0B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B1
theorem thirdOpenT0B2S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B2 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 11 (by decide +kernel) thirdOpenT0B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B2
theorem thirdOpenT0B3S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B3 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 4 (by decide +kernel) thirdOpenT0B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B3
theorem thirdOpenT0B4S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT0B4 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 1 (by decide +kernel) thirdOpenT0B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0B4

end Conjectures.Erdos.P931.JetThirdCore
