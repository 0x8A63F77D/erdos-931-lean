module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT5B5S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B5S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B5J23 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 11 fourthOpenT5B5S0 fourthOpenT5B5S12
theorem fourthOpenT5B5 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 23 (by decide +kernel) fourthOpenT5B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B5
theorem fourthOpenT5B6S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B6 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 11 (by decide +kernel) fourthOpenT5B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B6
theorem fourthOpenT5B7S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B7 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 4 (by decide +kernel) fourthOpenT5B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B7
theorem fourthOpenT5B8S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B8 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 1 (by decide +kernel) fourthOpenT5B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B8
theorem fourthOpenT5B9S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B9 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 11 (by decide +kernel) fourthOpenT5B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B9
theorem fourthOpenT5B10S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B10 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 4 (by decide +kernel) fourthOpenT5B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B10
theorem fourthOpenT5B11S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B11 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 1 (by decide +kernel) fourthOpenT5B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B11
theorem fourthOpenT5B12S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B12 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 4 (by decide +kernel) fourthOpenT5B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B12
theorem fourthOpenT5B13S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B13 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 1 (by decide +kernel) fourthOpenT5B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B13
theorem fourthOpenT5B14S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT5B14 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 1 (by decide +kernel) fourthOpenT5B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5B14

end Conjectures.Erdos.P931.JetThirdCore
