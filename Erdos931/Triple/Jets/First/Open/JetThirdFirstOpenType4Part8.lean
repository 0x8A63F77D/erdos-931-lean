module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B26S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B26 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 7 (by decide +kernel) firstOpenT4B26S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B26
theorem firstOpenT4B27S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B27 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 4 (by decide +kernel) firstOpenT4B27S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B27
theorem firstOpenT4B28S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B28 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 2 (by decide +kernel) firstOpenT4B28S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B28
theorem firstOpenT4B29S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B29 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 1 (by decide +kernel) firstOpenT4B29S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B29
theorem firstOpenT4B30S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B30S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B30J16 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 4 firstOpenT4B30S0 firstOpenT4B30S12
theorem firstOpenT4B30 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 16 (by decide +kernel) firstOpenT4B30J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B30
theorem firstOpenT4B31S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B31 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 11 (by decide +kernel) firstOpenT4B31S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B31
theorem firstOpenT4B32S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B32 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 7 (by decide +kernel) firstOpenT4B32S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B32
theorem firstOpenT4B33S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B33 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 4 (by decide +kernel) firstOpenT4B33S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B33
theorem firstOpenT4B34S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B34 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 2 (by decide +kernel) firstOpenT4B34S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B34
theorem firstOpenT4B35S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B35 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 1 (by decide +kernel) firstOpenT4B35S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B35
theorem firstOpenT4B36S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B36 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 7 (by decide +kernel) firstOpenT4B36S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B36
theorem firstOpenT4B37S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B37 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 4 (by decide +kernel) firstOpenT4B37S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B37
theorem firstOpenT4B38S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B38 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 2 (by decide +kernel) firstOpenT4B38S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B38
theorem firstOpenT4B39S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B39 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 1 (by decide +kernel) firstOpenT4B39S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B39
theorem firstOpenT4B40S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B40 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 2 (by decide +kernel) firstOpenT4B40S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B40
theorem firstOpenT4B41S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B41 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 1 (by decide +kernel) firstOpenT4B41S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B41

end Conjectures.Erdos.P931.JetThirdCore
