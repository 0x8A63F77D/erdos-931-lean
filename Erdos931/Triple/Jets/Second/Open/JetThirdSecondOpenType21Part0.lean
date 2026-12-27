module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT21B0S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B0S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B0S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B0J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 12 secondOpenT21B0S0 secondOpenT21B0S12
theorem secondOpenT21B0J31 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 7 secondOpenT21B0J24 secondOpenT21B0S24
theorem secondOpenT21B0 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 31 (by decide +kernel) secondOpenT21B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B0
theorem secondOpenT21B1S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B1S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B1J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 11 secondOpenT21B1S0 secondOpenT21B1S12
theorem secondOpenT21B1 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 23 (by decide +kernel) secondOpenT21B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B1
theorem secondOpenT21B2S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B2S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B2J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 4 secondOpenT21B2S0 secondOpenT21B2S12
theorem secondOpenT21B2 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 16 (by decide +kernel) secondOpenT21B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B2
theorem secondOpenT21B3S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B3 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 11 (by decide +kernel) secondOpenT21B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B3

end Conjectures.Erdos.P931.JetThirdCore
