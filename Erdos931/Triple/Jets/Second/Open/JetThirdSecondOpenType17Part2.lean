module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT17B5S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B5S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B5S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B5S36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B5J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 12 secondOpenT17B5S0 secondOpenT17B5S12
theorem secondOpenT17B5J36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 12 secondOpenT17B5J24 secondOpenT17B5S24
theorem secondOpenT17B5J41 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 5 secondOpenT17B5J36 secondOpenT17B5S36
theorem secondOpenT17B5 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 41 (by decide +kernel) secondOpenT17B5J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B5
theorem secondOpenT17B6S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B6S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B6J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 11 secondOpenT17B6S0 secondOpenT17B6S12
theorem secondOpenT17B6 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 23 (by decide +kernel) secondOpenT17B6J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B6
theorem secondOpenT17B7S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B7 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 11 (by decide +kernel) secondOpenT17B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B7
theorem secondOpenT17B8S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B8 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 4 (by decide +kernel) secondOpenT17B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B8
theorem secondOpenT17B9S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B9 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 1 (by decide +kernel) secondOpenT17B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B9

end Conjectures.Erdos.P931.JetThirdCore
