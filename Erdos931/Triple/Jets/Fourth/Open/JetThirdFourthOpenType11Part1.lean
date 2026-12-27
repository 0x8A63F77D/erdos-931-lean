module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT11B6S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B6 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 11 (by decide +kernel) fourthOpenT11B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B6
theorem fourthOpenT11B7S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B7 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 1 (by decide +kernel) fourthOpenT11B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B7
theorem fourthOpenT11B8S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B8 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 7 (by decide +kernel) fourthOpenT11B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B8
theorem fourthOpenT11B9S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B9 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 4 (by decide +kernel) fourthOpenT11B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B9
theorem fourthOpenT11B10S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B10 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 2 (by decide +kernel) fourthOpenT11B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B10
theorem fourthOpenT11B11S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT11B11 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 1 (by decide +kernel) fourthOpenT11B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11B11

end Conjectures.Erdos.P931.JetThirdCore
