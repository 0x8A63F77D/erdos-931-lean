module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT17B10S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B10S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B10S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 24 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B10J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 12 fourthOpenT17B10S0 fourthOpenT17B10S12
theorem fourthOpenT17B10J31 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 31 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 7 fourthOpenT17B10J24 fourthOpenT17B10S24
theorem fourthOpenT17B10 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 31 (by decide +kernel) fourthOpenT17B10J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B10
theorem fourthOpenT17B11S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B11S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B11J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 4 fourthOpenT17B11S0 fourthOpenT17B11S12
theorem fourthOpenT17B11 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 16 (by decide +kernel) fourthOpenT17B11J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B11
theorem fourthOpenT17B12S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B12 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 7 (by decide +kernel) fourthOpenT17B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B12
theorem fourthOpenT17B13S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B13 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 2 (by decide +kernel) fourthOpenT17B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B13
theorem fourthOpenT17B14S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B14S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B14J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 11 fourthOpenT17B14S0 fourthOpenT17B14S12
theorem fourthOpenT17B14 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 23 (by decide +kernel) fourthOpenT17B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B14

end Conjectures.Erdos.P931.JetThirdCore
