module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT22B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT22B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 4 (by decide +kernel) fourthOpenT22B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT22B0
theorem fourthOpenT22B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT22B1 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 1 (by decide +kernel) fourthOpenT22B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT22B1
theorem fourthOpenT22B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT22B2 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 1 (by decide +kernel) fourthOpenT22B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT22B2

end Conjectures.Erdos.P931.JetThirdCore
