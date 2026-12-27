module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B14S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B14S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B14J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 11 fourthOpenT16B14S0 fourthOpenT16B14S12
theorem fourthOpenT16B14 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 23 (by decide +kernel) fourthOpenT16B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B14
theorem fourthOpenT16B15S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B15S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B15J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 4 fourthOpenT16B15S0 fourthOpenT16B15S12
theorem fourthOpenT16B15 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 16 (by decide +kernel) fourthOpenT16B15J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B15
theorem fourthOpenT16B16S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B16 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 11 (by decide +kernel) fourthOpenT16B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B16
theorem fourthOpenT16B17S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B17 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 7 (by decide +kernel) fourthOpenT16B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B17
theorem fourthOpenT16B18S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B18 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 4 (by decide +kernel) fourthOpenT16B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B18
theorem fourthOpenT16B19S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B19 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 2 (by decide +kernel) fourthOpenT16B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B19
theorem fourthOpenT16B20S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B20 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 1 (by decide +kernel) fourthOpenT16B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B20

end Conjectures.Erdos.P931.JetThirdCore
