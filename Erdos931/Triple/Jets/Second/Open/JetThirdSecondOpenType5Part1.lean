module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT5B5S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B5S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B5J23 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 11 secondOpenT5B5S0 secondOpenT5B5S12
theorem secondOpenT5B5 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 23 (by decide +kernel) secondOpenT5B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B5
theorem secondOpenT5B6S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B6 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 11 (by decide +kernel) secondOpenT5B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B6
theorem secondOpenT5B7S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B7 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 4 (by decide +kernel) secondOpenT5B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B7
theorem secondOpenT5B8S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B8 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 1 (by decide +kernel) secondOpenT5B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B8
theorem secondOpenT5B9S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B9 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 11 (by decide +kernel) secondOpenT5B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B9
theorem secondOpenT5B10S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B10 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 4 (by decide +kernel) secondOpenT5B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B10
theorem secondOpenT5B11S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B11 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 1 (by decide +kernel) secondOpenT5B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B11
theorem secondOpenT5B12S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B12 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 4 (by decide +kernel) secondOpenT5B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B12
theorem secondOpenT5B13S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B13 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 1 (by decide +kernel) secondOpenT5B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B13
theorem secondOpenT5B14S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT5B14 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 1 (by decide +kernel) secondOpenT5B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5B14

end Conjectures.Erdos.P931.JetThirdCore
