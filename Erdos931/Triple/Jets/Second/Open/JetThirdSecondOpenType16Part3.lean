module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B4S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B4S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B4J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 11 secondOpenT16B4S0 secondOpenT16B4S12
theorem secondOpenT16B4 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 23 (by decide +kernel) secondOpenT16B4J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B4
theorem secondOpenT16B5S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B5S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B5J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 4 secondOpenT16B5S0 secondOpenT16B5S12
theorem secondOpenT16B5 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 16 (by decide +kernel) secondOpenT16B5J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B5
theorem secondOpenT16B6S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B6 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 11 (by decide +kernel) secondOpenT16B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B6
theorem secondOpenT16B7S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B7 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 7 (by decide +kernel) secondOpenT16B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B7
theorem secondOpenT16B8S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B8 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 4 (by decide +kernel) secondOpenT16B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B8
theorem secondOpenT16B9S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B9 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 2 (by decide +kernel) secondOpenT16B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B9
theorem secondOpenT16B10S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B10 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 1 (by decide +kernel) secondOpenT16B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B10

end Conjectures.Erdos.P931.JetThirdCore
