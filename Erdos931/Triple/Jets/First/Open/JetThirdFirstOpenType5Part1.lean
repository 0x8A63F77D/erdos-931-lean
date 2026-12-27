module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT5B5S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B5S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B5J23 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 11 firstOpenT5B5S0 firstOpenT5B5S12
theorem firstOpenT5B5 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 0 23 (by decide +kernel) firstOpenT5B5J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B5
theorem firstOpenT5B6S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B6 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 1 11 (by decide +kernel) firstOpenT5B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B6
theorem firstOpenT5B7S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B7 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 2 4 (by decide +kernel) firstOpenT5B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B7
theorem firstOpenT5B8S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B8 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 1 3 1 (by decide +kernel) firstOpenT5B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B8
theorem firstOpenT5B9S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B9 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 0 11 (by decide +kernel) firstOpenT5B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B9
theorem firstOpenT5B10S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B10 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 1 4 (by decide +kernel) firstOpenT5B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B10
theorem firstOpenT5B11S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B11 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 2 2 1 (by decide +kernel) firstOpenT5B11S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B11
theorem firstOpenT5B12S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B12 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 0 4 (by decide +kernel) firstOpenT5B12S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B12
theorem firstOpenT5B13S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B13 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 3 1 1 (by decide +kernel) firstOpenT5B13S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B13
theorem firstOpenT5B14S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B14 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 4 0 1 (by decide +kernel) firstOpenT5B14S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B14

end Conjectures.Erdos.P931.JetThirdCore
