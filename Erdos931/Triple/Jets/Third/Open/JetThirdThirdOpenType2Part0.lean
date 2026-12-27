module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT2B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT2B0 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 4 (by decide +kernel) thirdOpenT2B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT2B0
theorem thirdOpenT2B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT2B1 : blockCheck thirdOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 1 (by decide +kernel) thirdOpenT2B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT2B1

end Conjectures.Erdos.P931.JetThirdCore
