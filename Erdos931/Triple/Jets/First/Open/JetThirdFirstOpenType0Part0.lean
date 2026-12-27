module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT0B1S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B1S12 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B1J23 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 0 12 11 firstOpenT0B1S0 firstOpenT0B1S12
theorem firstOpenT0B1 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 1 23 (by decide +kernel) firstOpenT0B1J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B1
theorem firstOpenT0B2S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B2 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 2 11 (by decide +kernel) firstOpenT0B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B2
theorem firstOpenT0B3S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B3 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 3 4 (by decide +kernel) firstOpenT0B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B3
theorem firstOpenT0B4S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B4 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 0 4 1 (by decide +kernel) firstOpenT0B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B4
theorem firstOpenT0B5S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B5S12 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B5J23 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 11 firstOpenT0B5S0 firstOpenT0B5S12
theorem firstOpenT0B5 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 0 23 (by decide +kernel) firstOpenT0B5J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B5
theorem firstOpenT0B6S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B6 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 1 11 (by decide +kernel) firstOpenT0B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B6
theorem firstOpenT0B7S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B7 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 2 4 (by decide +kernel) firstOpenT0B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B7
theorem firstOpenT0B8S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT0B8 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 1⟩ 1 3 1 (by decide +kernel) firstOpenT0B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0B8

end Conjectures.Erdos.P931.JetThirdCore
