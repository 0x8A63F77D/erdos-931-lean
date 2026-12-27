module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT0B5S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B5S12 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B5J23 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 11 secondOpenT0B5S0 secondOpenT0B5S12
theorem secondOpenT0B5 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 23 (by decide +kernel) secondOpenT0B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B5
theorem secondOpenT0B6S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B6 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 11 (by decide +kernel) secondOpenT0B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B6
theorem secondOpenT0B7S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B7 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 4 (by decide +kernel) secondOpenT0B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B7
theorem secondOpenT0B8S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B8 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 1 (by decide +kernel) secondOpenT0B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B8
theorem secondOpenT0B9S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B9 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 11 (by decide +kernel) secondOpenT0B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B9
theorem secondOpenT0B10S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B10 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 4 (by decide +kernel) secondOpenT0B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B10
theorem secondOpenT0B11S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B11 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 1 (by decide +kernel) secondOpenT0B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B11
theorem secondOpenT0B12S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B12 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 4 (by decide +kernel) secondOpenT0B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B12
theorem secondOpenT0B13S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B13 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 1 (by decide +kernel) secondOpenT0B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B13
theorem secondOpenT0B14S0 : blockSlice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT0B14 : blockCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 1 (by decide +kernel) secondOpenT0B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0B14

end Conjectures.Erdos.P931.JetThirdCore
