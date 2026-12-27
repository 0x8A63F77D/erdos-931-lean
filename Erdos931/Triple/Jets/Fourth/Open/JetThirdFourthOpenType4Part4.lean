module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B5S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B5S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B5J23 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 11 fourthOpenT4B5S0 fourthOpenT4B5S12
theorem fourthOpenT4B5 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 23 (by decide +kernel) fourthOpenT4B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B5
theorem fourthOpenT4B6S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B6S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B6J16 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 4 fourthOpenT4B6S0 fourthOpenT4B6S12
theorem fourthOpenT4B6 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 16 (by decide +kernel) fourthOpenT4B6J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B6
theorem fourthOpenT4B7S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B7 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 11 (by decide +kernel) fourthOpenT4B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B7
theorem fourthOpenT4B8S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B8 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 7 (by decide +kernel) fourthOpenT4B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B8
theorem fourthOpenT4B9S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B9 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 4 (by decide +kernel) fourthOpenT4B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B9
theorem fourthOpenT4B10S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B10 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 2 (by decide +kernel) fourthOpenT4B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B10
theorem fourthOpenT4B11S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B11 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 1 (by decide +kernel) fourthOpenT4B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B11

end Conjectures.Erdos.P931.JetThirdCore
