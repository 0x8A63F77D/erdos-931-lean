module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B7S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B7S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B7S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B7S36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B7J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 12 secondOpenT10B7S0 secondOpenT10B7S12
theorem secondOpenT10B7J36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 12 secondOpenT10B7J24 secondOpenT10B7S24
theorem secondOpenT10B7J41 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 5 secondOpenT10B7J36 secondOpenT10B7S36
theorem secondOpenT10B7 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 41 (by decide +kernel) secondOpenT10B7J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B7
theorem secondOpenT10B8S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B8S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B8J23 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 11 secondOpenT10B8S0 secondOpenT10B8S12
theorem secondOpenT10B8 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 23 (by decide +kernel) secondOpenT10B8J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B8
theorem secondOpenT10B9S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B9 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 11 (by decide +kernel) secondOpenT10B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B9
theorem secondOpenT10B10S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B10 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 4 (by decide +kernel) secondOpenT10B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B10
theorem secondOpenT10B11S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B11 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 1 (by decide +kernel) secondOpenT10B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B11

end Conjectures.Erdos.P931.JetThirdCore
