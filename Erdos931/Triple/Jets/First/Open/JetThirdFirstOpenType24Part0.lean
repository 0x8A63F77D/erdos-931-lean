module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT24B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT24B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 0 4 (by decide +kernel) firstOpenT24B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT24B0
theorem firstOpenT24B1S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT24B1 : blockCheck firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 1 2 (by decide +kernel) firstOpenT24B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT24B1
theorem firstOpenT24B2S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT24B2 : blockCheck firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 3, 1⟩ 0 2 1 (by decide +kernel) firstOpenT24B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT24B2

end Conjectures.Erdos.P931.JetThirdCore
