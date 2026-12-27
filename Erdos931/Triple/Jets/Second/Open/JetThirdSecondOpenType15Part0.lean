module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT15B0S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT15B0 : blockCheck secondOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 2 (by decide +kernel) secondOpenT15B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT15B0

end Conjectures.Erdos.P931.JetThirdCore
