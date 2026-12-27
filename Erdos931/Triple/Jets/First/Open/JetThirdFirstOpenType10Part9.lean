module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B27S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B27 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 11 (by decide +kernel) firstOpenT10B27S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B27
theorem firstOpenT10B28S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B28 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 4 (by decide +kernel) firstOpenT10B28S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B28
theorem firstOpenT10B29S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B29 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 1 (by decide +kernel) firstOpenT10B29S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B29
theorem firstOpenT10B30S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B30S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B30J16 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 4 firstOpenT10B30S0 firstOpenT10B30S12
theorem firstOpenT10B30 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 16 (by decide +kernel) firstOpenT10B30J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B30
theorem firstOpenT10B31S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B31 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 7 (by decide +kernel) firstOpenT10B31S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B31
theorem firstOpenT10B32S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B32 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 2 (by decide +kernel) firstOpenT10B32S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B32
theorem firstOpenT10B33S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B33 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 11 (by decide +kernel) firstOpenT10B33S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B33
theorem firstOpenT10B34S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B34 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 4 (by decide +kernel) firstOpenT10B34S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B34
theorem firstOpenT10B35S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B35 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 1 (by decide +kernel) firstOpenT10B35S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B35
theorem firstOpenT10B36S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B36 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 7 (by decide +kernel) firstOpenT10B36S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B36
theorem firstOpenT10B37S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B37 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 2 (by decide +kernel) firstOpenT10B37S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B37
theorem firstOpenT10B38S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B38 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 4 (by decide +kernel) firstOpenT10B38S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B38
theorem firstOpenT10B39S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B39 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 1 (by decide +kernel) firstOpenT10B39S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B39
theorem firstOpenT10B40S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B40 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 2 (by decide +kernel) firstOpenT10B40S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B40
theorem firstOpenT10B41S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B41 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 1 (by decide +kernel) firstOpenT10B41S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B41

end Conjectures.Erdos.P931.JetThirdCore
