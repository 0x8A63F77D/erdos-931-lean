module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B0S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B0S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B0S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B0S36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B0S48 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B0S60 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 60 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B0J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 12 secondOpenT16B0S0 secondOpenT16B0S12
theorem secondOpenT16B0J36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 12 secondOpenT16B0J24 secondOpenT16B0S24
theorem secondOpenT16B0J48 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 12 secondOpenT16B0J36 secondOpenT16B0S36
theorem secondOpenT16B0J60 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 12 secondOpenT16B0J48 secondOpenT16B0S48
theorem secondOpenT16B0J67 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 67 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 7 secondOpenT16B0J60 secondOpenT16B0S60
theorem secondOpenT16B0 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 67 (by decide +kernel) secondOpenT16B0J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B0

end Conjectures.Erdos.P931.JetThirdCore
