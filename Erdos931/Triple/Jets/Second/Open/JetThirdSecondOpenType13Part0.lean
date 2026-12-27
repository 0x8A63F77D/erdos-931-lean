module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT13B0S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B0S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B0J23 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 11 secondOpenT13B0S0 secondOpenT13B0S12
theorem secondOpenT13B0 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 23 (by decide +kernel) secondOpenT13B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B0
theorem secondOpenT13B1S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B1 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 11 (by decide +kernel) secondOpenT13B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B1
theorem secondOpenT13B2S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B2 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 4 (by decide +kernel) secondOpenT13B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B2
theorem secondOpenT13B3S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B3 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 1 (by decide +kernel) secondOpenT13B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B3
theorem secondOpenT13B4S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B4 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 11 (by decide +kernel) secondOpenT13B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B4
theorem secondOpenT13B5S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B5 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 4 (by decide +kernel) secondOpenT13B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B5
theorem secondOpenT13B6S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B6 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 1 (by decide +kernel) secondOpenT13B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B6
theorem secondOpenT13B7S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B7 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 4 (by decide +kernel) secondOpenT13B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B7
theorem secondOpenT13B8S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B8 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 1 (by decide +kernel) secondOpenT13B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B8
theorem secondOpenT13B9S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT13B9 : blockCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 1 (by decide +kernel) secondOpenT13B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13B9

end Conjectures.Erdos.P931.JetThirdCore
