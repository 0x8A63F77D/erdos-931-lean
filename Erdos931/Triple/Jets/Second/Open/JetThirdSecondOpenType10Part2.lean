module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B2S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B2S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B2S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B2J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 12 secondOpenT10B2S0 secondOpenT10B2S12
theorem secondOpenT10B2J31 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 7 secondOpenT10B2J24 secondOpenT10B2S24
theorem secondOpenT10B2 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 31 (by decide +kernel) secondOpenT10B2J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B2
theorem secondOpenT10B3S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B3S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B3J16 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 4 secondOpenT10B3S0 secondOpenT10B3S12
theorem secondOpenT10B3 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 16 (by decide +kernel) secondOpenT10B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B3
theorem secondOpenT10B4S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B4 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 7 (by decide +kernel) secondOpenT10B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B4
theorem secondOpenT10B5S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B5 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 2 (by decide +kernel) secondOpenT10B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B5

end Conjectures.Erdos.P931.JetThirdCore
