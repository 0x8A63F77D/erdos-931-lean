module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT17B10S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B10S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 12 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B10S24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 24 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B10J24 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 12 secondOpenT17B10S0 secondOpenT17B10S12
theorem secondOpenT17B10J31 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 31 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 7 secondOpenT17B10J24 secondOpenT17B10S24
theorem secondOpenT17B10 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 31 (by decide +kernel) secondOpenT17B10J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B10
theorem secondOpenT17B11S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B11S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B11J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 4 secondOpenT17B11S0 secondOpenT17B11S12
theorem secondOpenT17B11 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 16 (by decide +kernel) secondOpenT17B11J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B11
theorem secondOpenT17B12S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B12 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 7 (by decide +kernel) secondOpenT17B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B12
theorem secondOpenT17B13S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B13 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 2 (by decide +kernel) secondOpenT17B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B13
theorem secondOpenT17B14S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B14S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B14J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 11 secondOpenT17B14S0 secondOpenT17B14S12
theorem secondOpenT17B14 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 23 (by decide +kernel) secondOpenT17B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B14

end Conjectures.Erdos.P931.JetThirdCore
