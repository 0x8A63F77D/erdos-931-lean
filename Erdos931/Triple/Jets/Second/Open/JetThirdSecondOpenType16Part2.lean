module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B2S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B2S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B2S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B2S36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 36 5 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B2J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 12 secondOpenT16B2S0 secondOpenT16B2S12
theorem secondOpenT16B2J36 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 12 secondOpenT16B2J24 secondOpenT16B2S24
theorem secondOpenT16B2J41 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 41 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 5 secondOpenT16B2J36 secondOpenT16B2S36
theorem secondOpenT16B2 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 41 (by decide +kernel) secondOpenT16B2J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B2
theorem secondOpenT16B3S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B3S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B3S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B3J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 12 secondOpenT16B3S0 secondOpenT16B3S12
theorem secondOpenT16B3J31 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 7 secondOpenT16B3J24 secondOpenT16B3S24
theorem secondOpenT16B3 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 31 (by decide +kernel) secondOpenT16B3J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B3

end Conjectures.Erdos.P931.JetThirdCore
