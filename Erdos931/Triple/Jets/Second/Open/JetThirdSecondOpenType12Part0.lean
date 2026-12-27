module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT12B0S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT12B0 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 7 (by decide +kernel) secondOpenT12B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT12B0
theorem secondOpenT12B1S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT12B1 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 4 (by decide +kernel) secondOpenT12B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT12B1
theorem secondOpenT12B2S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT12B2 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 2 (by decide +kernel) secondOpenT12B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT12B2
theorem secondOpenT12B3S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT12B3 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 1 (by decide +kernel) secondOpenT12B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT12B3

end Conjectures.Erdos.P931.JetThirdCore
