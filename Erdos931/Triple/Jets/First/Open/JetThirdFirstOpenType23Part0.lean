module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT23B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT23B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 2 (by decide +kernel) firstOpenT23B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT23B0

end Conjectures.Erdos.P931.JetThirdCore
