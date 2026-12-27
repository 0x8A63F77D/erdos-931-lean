module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B6S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B6S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B6S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B6S36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B6S48 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 48 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B6S60 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 60 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B6J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 12 secondOpenT10B6S0 secondOpenT10B6S12
theorem secondOpenT10B6J36 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 12 secondOpenT10B6J24 secondOpenT10B6S24
theorem secondOpenT10B6J48 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 12 secondOpenT10B6J36 secondOpenT10B6S36
theorem secondOpenT10B6J60 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 12 secondOpenT10B6J48 secondOpenT10B6S48
theorem secondOpenT10B6J67 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 67 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 7 secondOpenT10B6J60 secondOpenT10B6S60
theorem secondOpenT10B6 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 67 (by decide +kernel) secondOpenT10B6J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B6

end Conjectures.Erdos.P931.JetThirdCore
