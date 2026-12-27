module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT1B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT1B0S12 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT1B0J23 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 11 thirdOpenT1B0S0 thirdOpenT1B0S12
theorem thirdOpenT1B0 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 23 (by decide +kernel) thirdOpenT1B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT1B0
theorem thirdOpenT1B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT1B1 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 4 (by decide +kernel) thirdOpenT1B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT1B1
theorem thirdOpenT1B2S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT1B2 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 11 (by decide +kernel) thirdOpenT1B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT1B2
theorem thirdOpenT1B3S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT1B3 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 1 (by decide +kernel) thirdOpenT1B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT1B3
theorem thirdOpenT1B4S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT1B4 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 4 (by decide +kernel) thirdOpenT1B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT1B4
theorem thirdOpenT1B5S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT1B5 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 1 (by decide +kernel) thirdOpenT1B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT1B5

end Conjectures.Erdos.P931.JetThirdCore
