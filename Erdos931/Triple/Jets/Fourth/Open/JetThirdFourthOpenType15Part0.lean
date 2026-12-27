module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT15B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT15B0 : blockCheck fourthOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 2 (by decide +kernel) fourthOpenT15B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT15B0

end Conjectures.Erdos.P931.JetThirdCore
