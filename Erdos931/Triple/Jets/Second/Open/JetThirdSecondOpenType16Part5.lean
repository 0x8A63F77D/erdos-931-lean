module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B12S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B12S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B12S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B12S36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B12J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 12 secondOpenT16B12S0 secondOpenT16B12S12
theorem secondOpenT16B12J36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 12 secondOpenT16B12J24 secondOpenT16B12S24
theorem secondOpenT16B12J41 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 5 secondOpenT16B12J36 secondOpenT16B12S36
theorem secondOpenT16B12 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 41 (by decide +kernel) secondOpenT16B12J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B12
theorem secondOpenT16B13S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B13S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B13S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B13J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 12 secondOpenT16B13S0 secondOpenT16B13S12
theorem secondOpenT16B13J31 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 7 secondOpenT16B13J24 secondOpenT16B13S24
theorem secondOpenT16B13 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 31 (by decide +kernel) secondOpenT16B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B13

end Conjectures.Erdos.P931.JetThirdCore
