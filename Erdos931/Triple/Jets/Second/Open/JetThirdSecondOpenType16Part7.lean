module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B21S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B21S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B21S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B21S36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B21J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 12 secondOpenT16B21S0 secondOpenT16B21S12
theorem secondOpenT16B21J36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 12 secondOpenT16B21J24 secondOpenT16B21S24
theorem secondOpenT16B21J41 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 5 secondOpenT16B21J36 secondOpenT16B21S36
theorem secondOpenT16B21 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 0 41 (by decide +kernel) secondOpenT16B21J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B21
theorem secondOpenT16B22S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B22S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B22S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B22J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 12 secondOpenT16B22S0 secondOpenT16B22S12
theorem secondOpenT16B22J31 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 7 secondOpenT16B22J24 secondOpenT16B22S24
theorem secondOpenT16B22 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 1 31 (by decide +kernel) secondOpenT16B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B22

end Conjectures.Erdos.P931.JetThirdCore
