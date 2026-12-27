module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT14B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT14B0 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 4 (by decide +kernel) thirdOpenT14B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT14B0
theorem thirdOpenT14B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT14B1 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 1 (by decide +kernel) thirdOpenT14B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT14B1

end Conjectures.Erdos.P931.JetThirdCore
