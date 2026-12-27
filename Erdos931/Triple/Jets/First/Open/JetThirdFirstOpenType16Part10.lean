module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B34S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B34 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 7 (by decide +kernel) firstOpenT16B34S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B34
theorem firstOpenT16B35S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B35 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 4 (by decide +kernel) firstOpenT16B35S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B35
theorem firstOpenT16B36S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B36 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 2 (by decide +kernel) firstOpenT16B36S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B36
theorem firstOpenT16B37S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B37 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 1 (by decide +kernel) firstOpenT16B37S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B37
theorem firstOpenT16B38S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B38S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B38J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 11 firstOpenT16B38S0 firstOpenT16B38S12
theorem firstOpenT16B38 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 23 (by decide +kernel) firstOpenT16B38J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B38
theorem firstOpenT16B39S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B39S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B39J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 4 firstOpenT16B39S0 firstOpenT16B39S12
theorem firstOpenT16B39 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 16 (by decide +kernel) firstOpenT16B39J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B39
theorem firstOpenT16B40S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B40 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 11 (by decide +kernel) firstOpenT16B40S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B40
theorem firstOpenT16B41S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B41 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 7 (by decide +kernel) firstOpenT16B41S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B41
theorem firstOpenT16B42S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B42 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 4 (by decide +kernel) firstOpenT16B42S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B42
theorem firstOpenT16B43S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B43 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 2 (by decide +kernel) firstOpenT16B43S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B43
theorem firstOpenT16B44S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B44 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 1 (by decide +kernel) firstOpenT16B44S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B44

end Conjectures.Erdos.P931.JetThirdCore
