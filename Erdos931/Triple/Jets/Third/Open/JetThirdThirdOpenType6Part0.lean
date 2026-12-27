module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT6B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT6B0S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT6B0J16 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 4 thirdOpenT6B0S0 thirdOpenT6B0S12
theorem thirdOpenT6B0 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 16 (by decide +kernel) thirdOpenT6B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT6B0
theorem thirdOpenT6B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT6B1 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 4 (by decide +kernel) thirdOpenT6B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT6B1
theorem thirdOpenT6B2S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT6B2 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 7 (by decide +kernel) thirdOpenT6B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT6B2
theorem thirdOpenT6B3S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT6B3 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 1 (by decide +kernel) thirdOpenT6B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT6B3
theorem thirdOpenT6B4S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT6B4 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 2 (by decide +kernel) thirdOpenT6B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT6B4

end Conjectures.Erdos.P931.JetThirdCore
