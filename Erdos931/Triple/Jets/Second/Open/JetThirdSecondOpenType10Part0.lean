module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B0S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B0S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B0S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B0S36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B0S48 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 48 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B0S60 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 60 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B0S72 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 72 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B0J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 12 secondOpenT10B0S0 secondOpenT10B0S12
theorem secondOpenT10B0J36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 12 secondOpenT10B0J24 secondOpenT10B0S24
theorem secondOpenT10B0J48 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 12 secondOpenT10B0J36 secondOpenT10B0S36
theorem secondOpenT10B0J60 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 12 secondOpenT10B0J48 secondOpenT10B0S48
theorem secondOpenT10B0J72 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 12 secondOpenT10B0J60 secondOpenT10B0S60
theorem secondOpenT10B0J83 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 11 secondOpenT10B0J72 secondOpenT10B0S72
theorem secondOpenT10B0 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 83 (by decide +kernel) secondOpenT10B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B0

end Conjectures.Erdos.P931.JetThirdCore
