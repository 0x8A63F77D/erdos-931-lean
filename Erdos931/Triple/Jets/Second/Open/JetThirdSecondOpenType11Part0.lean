module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT11B0S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B0S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B0S24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B0J24 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 12 secondOpenT11B0S0 secondOpenT11B0S12
theorem secondOpenT11B0J31 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 7 secondOpenT11B0J24 secondOpenT11B0S24
theorem secondOpenT11B0 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 31 (by decide +kernel) secondOpenT11B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B0
theorem secondOpenT11B1S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B1 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 7 (by decide +kernel) secondOpenT11B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B1
theorem secondOpenT11B2S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B2S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B2J23 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 11 secondOpenT11B2S0 secondOpenT11B2S12
theorem secondOpenT11B2 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 23 (by decide +kernel) secondOpenT11B2J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B2
theorem secondOpenT11B3S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B3 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 4 (by decide +kernel) secondOpenT11B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B3
theorem secondOpenT11B4S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B4S12 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B4J16 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 4 secondOpenT11B4S0 secondOpenT11B4S12
theorem secondOpenT11B4 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 16 (by decide +kernel) secondOpenT11B4J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B4
theorem secondOpenT11B5S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B5 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 2 (by decide +kernel) secondOpenT11B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B5

end Conjectures.Erdos.P931.JetThirdCore
