module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT14B0S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT14B0 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 4 (by decide +kernel) secondOpenT14B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT14B0
theorem secondOpenT14B1S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT14B1 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 1 (by decide +kernel) secondOpenT14B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT14B1

end Conjectures.Erdos.P931.JetThirdCore
