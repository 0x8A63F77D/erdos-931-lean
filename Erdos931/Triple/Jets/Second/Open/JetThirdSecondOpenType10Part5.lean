module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B12S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B12S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B12S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B12S36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B12S48 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 48 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B12J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 12 secondOpenT10B12S0 secondOpenT10B12S12
theorem secondOpenT10B12J36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 12 secondOpenT10B12J24 secondOpenT10B12S24
theorem secondOpenT10B12J48 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 12 secondOpenT10B12J36 secondOpenT10B12S36
theorem secondOpenT10B12J53 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 53 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 5 secondOpenT10B12J48 secondOpenT10B12S48
theorem secondOpenT10B12 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 53 (by decide +kernel) secondOpenT10B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B12

end Conjectures.Erdos.P931.JetThirdCore
