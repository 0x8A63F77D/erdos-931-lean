module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B11S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B11S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B11S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B11S36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B11S48 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B11J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 12 secondOpenT16B11S0 secondOpenT16B11S12
theorem secondOpenT16B11J36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 12 secondOpenT16B11J24 secondOpenT16B11S24
theorem secondOpenT16B11J48 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 12 secondOpenT16B11J36 secondOpenT16B11S36
theorem secondOpenT16B11J53 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 5 secondOpenT16B11J48 secondOpenT16B11S48
theorem secondOpenT16B11 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 53 (by decide +kernel) secondOpenT16B11J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B11

end Conjectures.Erdos.P931.JetThirdCore
