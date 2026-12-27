module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT22B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT22B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 4 (by decide +kernel) thirdOpenT22B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT22B0
theorem thirdOpenT22B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT22B1 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 1 (by decide +kernel) thirdOpenT22B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT22B1
theorem thirdOpenT22B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT22B2 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 1 (by decide +kernel) thirdOpenT22B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT22B2

end Conjectures.Erdos.P931.JetThirdCore
