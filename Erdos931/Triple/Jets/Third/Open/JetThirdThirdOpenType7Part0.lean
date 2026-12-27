module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT7B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT7B0 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 4⟩ 0 0 4 (by decide +kernel) thirdOpenT7B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT7B0
theorem thirdOpenT7B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT7B1 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 4⟩ 1 0 1 (by decide +kernel) thirdOpenT7B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT7B1

end Conjectures.Erdos.P931.JetThirdCore
