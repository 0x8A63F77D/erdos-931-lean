module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT9B0S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT9B0 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 0 4 (by decide +kernel) firstOpenT9B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT9B0
theorem firstOpenT9B1S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT9B1 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 2⟩ 0 1 1 (by decide +kernel) firstOpenT9B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT9B1

end Conjectures.Erdos.P931.JetThirdCore
