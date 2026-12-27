module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT17B15S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B15 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 11 (by decide +kernel) fourthOpenT17B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B15
theorem fourthOpenT17B16S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B16 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 4 (by decide +kernel) fourthOpenT17B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B16
theorem fourthOpenT17B17S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B17 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 1 (by decide +kernel) fourthOpenT17B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B17
theorem fourthOpenT17B18S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B18S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B18J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 4 fourthOpenT17B18S0 fourthOpenT17B18S12
theorem fourthOpenT17B18 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 16 (by decide +kernel) fourthOpenT17B18J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B18
theorem fourthOpenT17B19S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B19 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 7 (by decide +kernel) fourthOpenT17B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B19
theorem fourthOpenT17B20S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B20 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 2 (by decide +kernel) fourthOpenT17B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B20
theorem fourthOpenT17B21S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B21 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 11 (by decide +kernel) fourthOpenT17B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B21
theorem fourthOpenT17B22S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B22 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 4 (by decide +kernel) fourthOpenT17B22S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B22
theorem fourthOpenT17B23S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B23 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 1 (by decide +kernel) fourthOpenT17B23S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B23
theorem fourthOpenT17B24S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B24 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 7 (by decide +kernel) fourthOpenT17B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B24
theorem fourthOpenT17B25S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B25 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 2 (by decide +kernel) fourthOpenT17B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B25
theorem fourthOpenT17B26S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B26 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 4 (by decide +kernel) fourthOpenT17B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B26
theorem fourthOpenT17B27S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B27 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 1 (by decide +kernel) fourthOpenT17B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B27
theorem fourthOpenT17B28S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B28 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 2 (by decide +kernel) fourthOpenT17B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B28
theorem fourthOpenT17B29S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B29 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 1 (by decide +kernel) fourthOpenT17B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B29

end Conjectures.Erdos.P931.JetThirdCore
