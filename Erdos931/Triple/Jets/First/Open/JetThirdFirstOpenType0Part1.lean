module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT0B9S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B9 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 0 11 (by decide +kernel) firstOpenT0B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B9
theorem firstOpenT0B10S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B10 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 1 4 (by decide +kernel) firstOpenT0B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B10
theorem firstOpenT0B11S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B11 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 2 2 1 (by decide +kernel) firstOpenT0B11S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B11
theorem firstOpenT0B12S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B12 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 0 4 (by decide +kernel) firstOpenT0B12S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B12
theorem firstOpenT0B13S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B13 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 3 1 1 (by decide +kernel) firstOpenT0B13S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B13
theorem firstOpenT0B14S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B14 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 4 0 1 (by decide +kernel) firstOpenT0B14S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B14

end Conjectures.Erdos.P931.JetThirdCore
