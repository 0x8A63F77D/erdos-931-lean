module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT23B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT23B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 2 (by decide +kernel) fourthOpenT23B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT23B0

end Conjectures.Erdos.P931.JetThirdCore
