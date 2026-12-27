module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT9B0S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT9B0 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 4 (by decide +kernel) thirdOpenT9B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT9B0
theorem thirdOpenT9B1S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT9B1 : blockCheck thirdOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 1 (by decide +kernel) thirdOpenT9B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT9B1

end Conjectures.Erdos.P931.JetThirdCore
