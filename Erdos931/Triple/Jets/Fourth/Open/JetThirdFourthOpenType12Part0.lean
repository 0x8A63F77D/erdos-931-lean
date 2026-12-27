module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT12B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT12B0 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 7 (by decide +kernel) fourthOpenT12B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT12B0
theorem fourthOpenT12B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT12B1 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 4 (by decide +kernel) fourthOpenT12B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT12B1
theorem fourthOpenT12B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT12B2 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 2 (by decide +kernel) fourthOpenT12B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT12B2
theorem fourthOpenT12B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT12B3 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 1 (by decide +kernel) fourthOpenT12B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT12B3

end Conjectures.Erdos.P931.JetThirdCore
