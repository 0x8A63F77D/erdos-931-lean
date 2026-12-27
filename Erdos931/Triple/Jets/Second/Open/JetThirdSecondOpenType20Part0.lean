module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT20B0S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT20B0 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 1 (by decide +kernel) secondOpenT20B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT20B0

end Conjectures.Erdos.P931.JetThirdCore
