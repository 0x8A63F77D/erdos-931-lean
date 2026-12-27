module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT3B0S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT3B0 : blockCheck firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 0 11 (by decide +kernel) firstOpenT3B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT3B0
theorem firstOpenT3B1S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT3B1 : blockCheck firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 1 4 (by decide +kernel) firstOpenT3B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT3B1
theorem firstOpenT3B2S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT3B2 : blockCheck firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 0 2 1 (by decide +kernel) firstOpenT3B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT3B2
theorem firstOpenT3B3S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT3B3 : blockCheck firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 2, 1⟩ 1 0 1 (by decide +kernel) firstOpenT3B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT3B3

end Conjectures.Erdos.P931.JetThirdCore
