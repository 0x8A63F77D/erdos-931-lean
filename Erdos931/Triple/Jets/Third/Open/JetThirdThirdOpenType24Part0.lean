module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT24B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT24B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 4 (by decide +kernel) thirdOpenT24B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT24B0
theorem thirdOpenT24B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT24B1 : blockCheck thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 2 (by decide +kernel) thirdOpenT24B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT24B1
theorem thirdOpenT24B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT24B2 : blockCheck thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 1 (by decide +kernel) thirdOpenT24B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT24B2

end Conjectures.Erdos.P931.JetThirdCore
