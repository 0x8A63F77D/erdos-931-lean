module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT3B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT3B0 : blockCheck thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 11 (by decide +kernel) thirdOpenT3B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT3B0
theorem thirdOpenT3B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT3B1 : blockCheck thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 4 (by decide +kernel) thirdOpenT3B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT3B1
theorem thirdOpenT3B2S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT3B2 : blockCheck thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 1 (by decide +kernel) thirdOpenT3B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT3B2
theorem thirdOpenT3B3S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT3B3 : blockCheck thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 1 (by decide +kernel) thirdOpenT3B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT3B3

end Conjectures.Erdos.P931.JetThirdCore
