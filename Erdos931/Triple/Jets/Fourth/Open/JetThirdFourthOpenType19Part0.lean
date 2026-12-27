module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT19B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT19B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 7 (by decide +kernel) fourthOpenT19B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT19B0
theorem fourthOpenT19B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT19B1 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 4 (by decide +kernel) fourthOpenT19B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT19B1
theorem fourthOpenT19B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT19B2 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 2 (by decide +kernel) fourthOpenT19B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT19B2
theorem fourthOpenT19B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT19B3 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 1 (by decide +kernel) fourthOpenT19B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT19B3

end Conjectures.Erdos.P931.JetThirdCore
