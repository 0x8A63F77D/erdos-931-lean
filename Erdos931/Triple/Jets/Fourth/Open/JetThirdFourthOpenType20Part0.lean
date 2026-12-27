module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT20B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT20B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 1 (by decide +kernel) fourthOpenT20B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT20B0

end Conjectures.Erdos.P931.JetThirdCore
