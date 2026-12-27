module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT21B4S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B4 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 7 (by decide +kernel) fourthOpenT21B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B4
theorem fourthOpenT21B5S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B5 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 4 (by decide +kernel) fourthOpenT21B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B5
theorem fourthOpenT21B6S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B6 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 2 (by decide +kernel) fourthOpenT21B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B6
theorem fourthOpenT21B7S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B7 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 1 (by decide +kernel) fourthOpenT21B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B7
theorem fourthOpenT21B8S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B8S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B8J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 4 fourthOpenT21B8S0 fourthOpenT21B8S12
theorem fourthOpenT21B8 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 16 (by decide +kernel) fourthOpenT21B8J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B8
theorem fourthOpenT21B9S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B9 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 11 (by decide +kernel) fourthOpenT21B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B9
theorem fourthOpenT21B10S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B10 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 7 (by decide +kernel) fourthOpenT21B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B10
theorem fourthOpenT21B11S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B11 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 4 (by decide +kernel) fourthOpenT21B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B11
theorem fourthOpenT21B12S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B12 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 2 (by decide +kernel) fourthOpenT21B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B12
theorem fourthOpenT21B13S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B13 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 1 (by decide +kernel) fourthOpenT21B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B13
theorem fourthOpenT21B14S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B14 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 7 (by decide +kernel) fourthOpenT21B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B14
theorem fourthOpenT21B15S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B15 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 4 (by decide +kernel) fourthOpenT21B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B15
theorem fourthOpenT21B16S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B16 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 2 (by decide +kernel) fourthOpenT21B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B16
theorem fourthOpenT21B17S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B17 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 1 (by decide +kernel) fourthOpenT21B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B17
theorem fourthOpenT21B18S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B18 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 2 (by decide +kernel) fourthOpenT21B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B18
theorem fourthOpenT21B19S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT21B19 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 1 (by decide +kernel) fourthOpenT21B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21B19

end Conjectures.Erdos.P931.JetThirdCore
