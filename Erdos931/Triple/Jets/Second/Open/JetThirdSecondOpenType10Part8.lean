module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B22S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B22S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B22S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B22J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 12 secondOpenT10B22S0 secondOpenT10B22S12
theorem secondOpenT10B22J31 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 7 secondOpenT10B22J24 secondOpenT10B22S24
theorem secondOpenT10B22 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 31 (by decide +kernel) secondOpenT10B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B22
theorem secondOpenT10B23S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B23S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B23J16 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 4 secondOpenT10B23S0 secondOpenT10B23S12
theorem secondOpenT10B23 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 16 (by decide +kernel) secondOpenT10B23J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B23
theorem secondOpenT10B24S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B24 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 7 (by decide +kernel) secondOpenT10B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B24
theorem secondOpenT10B25S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B25 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 2 (by decide +kernel) secondOpenT10B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B25
theorem secondOpenT10B26S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B26S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B26J23 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 11 secondOpenT10B26S0 secondOpenT10B26S12
theorem secondOpenT10B26 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 23 (by decide +kernel) secondOpenT10B26J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B26

end Conjectures.Erdos.P931.JetThirdCore
