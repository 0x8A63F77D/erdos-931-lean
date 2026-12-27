module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10B13S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B13S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B13S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B13J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 12 secondOpenT10B13S0 secondOpenT10B13S12
theorem secondOpenT10B13J31 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 7 secondOpenT10B13J24 secondOpenT10B13S24
theorem secondOpenT10B13 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 31 (by decide +kernel) secondOpenT10B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B13
theorem secondOpenT10B14S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B14S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B14J16 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 4 secondOpenT10B14S0 secondOpenT10B14S12
theorem secondOpenT10B14 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 16 (by decide +kernel) secondOpenT10B14J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B14
theorem secondOpenT10B15S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B15 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 7 (by decide +kernel) secondOpenT10B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B15
theorem secondOpenT10B16S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT10B16 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 2 (by decide +kernel) secondOpenT10B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10B16

end Conjectures.Erdos.P931.JetThirdCore
