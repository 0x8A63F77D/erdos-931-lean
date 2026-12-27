module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B4S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B4S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B4J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 11 fourthOpenT16B4S0 fourthOpenT16B4S12
theorem fourthOpenT16B4 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 23 (by decide +kernel) fourthOpenT16B4J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B4
theorem fourthOpenT16B5S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B5S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B5J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 4 fourthOpenT16B5S0 fourthOpenT16B5S12
theorem fourthOpenT16B5 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 16 (by decide +kernel) fourthOpenT16B5J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B5
theorem fourthOpenT16B6S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B6 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 11 (by decide +kernel) fourthOpenT16B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B6
theorem fourthOpenT16B7S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B7 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 7 (by decide +kernel) fourthOpenT16B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B7
theorem fourthOpenT16B8S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B8 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 4 (by decide +kernel) fourthOpenT16B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B8
theorem fourthOpenT16B9S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B9 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 2 (by decide +kernel) fourthOpenT16B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B9
theorem fourthOpenT16B10S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B10 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 1 (by decide +kernel) fourthOpenT16B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B10

end Conjectures.Erdos.P931.JetThirdCore
