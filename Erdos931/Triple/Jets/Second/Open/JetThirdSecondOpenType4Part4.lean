module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B5S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B5S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B5J23 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 11 secondOpenT4B5S0 secondOpenT4B5S12
theorem secondOpenT4B5 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 23 (by decide +kernel) secondOpenT4B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B5
theorem secondOpenT4B6S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B6S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B6J16 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 4 secondOpenT4B6S0 secondOpenT4B6S12
theorem secondOpenT4B6 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 16 (by decide +kernel) secondOpenT4B6J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B6
theorem secondOpenT4B7S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B7 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 11 (by decide +kernel) secondOpenT4B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B7
theorem secondOpenT4B8S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B8 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 7 (by decide +kernel) secondOpenT4B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B8
theorem secondOpenT4B9S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B9 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 4 (by decide +kernel) secondOpenT4B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B9
theorem secondOpenT4B10S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B10 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 2 (by decide +kernel) secondOpenT4B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B10
theorem secondOpenT4B11S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B11 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 1 (by decide +kernel) secondOpenT4B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B11

end Conjectures.Erdos.P931.JetThirdCore
