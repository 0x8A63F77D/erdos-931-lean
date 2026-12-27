module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B30S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B30S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B30S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B30J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 12 secondOpenT16B30S0 secondOpenT16B30S12
theorem secondOpenT16B30J31 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 7 secondOpenT16B30J24 secondOpenT16B30S24
theorem secondOpenT16B30 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 31 (by decide +kernel) secondOpenT16B30J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B30
theorem secondOpenT16B31S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B31S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B31J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 11 secondOpenT16B31S0 secondOpenT16B31S12
theorem secondOpenT16B31 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 23 (by decide +kernel) secondOpenT16B31J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B31
theorem secondOpenT16B32S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B32S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B32J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 4 secondOpenT16B32S0 secondOpenT16B32S12
theorem secondOpenT16B32 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 16 (by decide +kernel) secondOpenT16B32J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B32
theorem secondOpenT16B33S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B33 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 11 (by decide +kernel) secondOpenT16B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B33

end Conjectures.Erdos.P931.JetThirdCore
