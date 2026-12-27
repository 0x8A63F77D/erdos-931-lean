module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT17B1S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B1S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B1S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B1J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 12 secondOpenT17B1S0 secondOpenT17B1S12
theorem secondOpenT17B1J31 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 7 secondOpenT17B1J24 secondOpenT17B1S24
theorem secondOpenT17B1 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 31 (by decide +kernel) secondOpenT17B1J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B1
theorem secondOpenT17B2S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B2S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B2J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 4 secondOpenT17B2S0 secondOpenT17B2S12
theorem secondOpenT17B2 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 16 (by decide +kernel) secondOpenT17B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B2
theorem secondOpenT17B3S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B3 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 7 (by decide +kernel) secondOpenT17B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B3
theorem secondOpenT17B4S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B4 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 2 (by decide +kernel) secondOpenT17B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B4

end Conjectures.Erdos.P931.JetThirdCore
