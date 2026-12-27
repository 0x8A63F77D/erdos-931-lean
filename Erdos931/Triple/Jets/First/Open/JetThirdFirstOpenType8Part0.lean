module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT8B0S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B0S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B0J16 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 4 firstOpenT8B0S0 firstOpenT8B0S12
theorem firstOpenT8B0 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 0 16 (by decide +kernel) firstOpenT8B0J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B0
theorem firstOpenT8B1S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B1 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 1 11 (by decide +kernel) firstOpenT8B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B1
theorem firstOpenT8B2S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B2 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 2 7 (by decide +kernel) firstOpenT8B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B2
theorem firstOpenT8B3S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B3 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 3 4 (by decide +kernel) firstOpenT8B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B3
theorem firstOpenT8B4S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B4 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 4 2 (by decide +kernel) firstOpenT8B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B4
theorem firstOpenT8B5S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B5 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 0 5 1 (by decide +kernel) firstOpenT8B5S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B5
theorem firstOpenT8B6S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B6 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 0 2 (by decide +kernel) firstOpenT8B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B6
theorem firstOpenT8B7S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT8B7 : blockCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 2, 1⟩ 1 1 1 (by decide +kernel) firstOpenT8B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8B7

end Conjectures.Erdos.P931.JetThirdCore
