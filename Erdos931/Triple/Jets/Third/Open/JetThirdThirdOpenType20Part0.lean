module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT20B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT20B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 1 (by decide +kernel) thirdOpenT20B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT20B0

end Conjectures.Erdos.P931.JetThirdCore
