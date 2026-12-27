module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT15B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT15B0 : blockCheck thirdOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 2 (by decide +kernel) thirdOpenT15B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT15B0

end Conjectures.Erdos.P931.JetThirdCore
