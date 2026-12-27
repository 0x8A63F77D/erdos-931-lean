module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B5S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B5S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B5J23 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 11 firstOpenT4B5S0 firstOpenT4B5S12
theorem firstOpenT4B5 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 5 23 (by decide +kernel) firstOpenT4B5J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B5
theorem firstOpenT4B6S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B6S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B6J16 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 4 firstOpenT4B6S0 firstOpenT4B6S12
theorem firstOpenT4B6 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 6 16 (by decide +kernel) firstOpenT4B6J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B6
theorem firstOpenT4B7S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B7 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 7 11 (by decide +kernel) firstOpenT4B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B7
theorem firstOpenT4B8S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B8 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 8 7 (by decide +kernel) firstOpenT4B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B8
theorem firstOpenT4B9S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B9 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 9 4 (by decide +kernel) firstOpenT4B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B9
theorem firstOpenT4B10S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B10 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 10 2 (by decide +kernel) firstOpenT4B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B10
theorem firstOpenT4B11S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B11 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 11 1 (by decide +kernel) firstOpenT4B11S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B11

end Conjectures.Erdos.P931.JetThirdCore
