module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT2B0S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT2B0 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 3⟩ 0 0 4 (by decide +kernel) firstOpenT2B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT2B0
theorem firstOpenT2B1S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT2B1 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 3⟩ 1 0 1 (by decide +kernel) firstOpenT2B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT2B1

end Conjectures.Erdos.P931.JetThirdCore
