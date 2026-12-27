module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT12B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT12B0 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 7 (by decide +kernel) thirdOpenT12B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT12B0
theorem thirdOpenT12B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT12B1 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 4 (by decide +kernel) thirdOpenT12B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT12B1
theorem thirdOpenT12B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT12B2 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 2 (by decide +kernel) thirdOpenT12B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT12B2
theorem thirdOpenT12B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT12B3 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 1 (by decide +kernel) thirdOpenT12B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT12B3

end Conjectures.Erdos.P931.JetThirdCore
