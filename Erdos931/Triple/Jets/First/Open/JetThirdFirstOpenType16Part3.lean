module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B4S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B4S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B4J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 11 firstOpenT16B4S0 firstOpenT16B4S12
theorem firstOpenT16B4 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 4 23 (by decide +kernel) firstOpenT16B4J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B4
theorem firstOpenT16B5S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B5S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B5J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 4 firstOpenT16B5S0 firstOpenT16B5S12
theorem firstOpenT16B5 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 5 16 (by decide +kernel) firstOpenT16B5J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B5
theorem firstOpenT16B6S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B6 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 6 11 (by decide +kernel) firstOpenT16B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B6
theorem firstOpenT16B7S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B7 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 7 7 (by decide +kernel) firstOpenT16B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B7
theorem firstOpenT16B8S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B8 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 8 4 (by decide +kernel) firstOpenT16B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B8
theorem firstOpenT16B9S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B9 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 9 2 (by decide +kernel) firstOpenT16B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B9
theorem firstOpenT16B10S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B10 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 10 1 (by decide +kernel) firstOpenT16B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B10

end Conjectures.Erdos.P931.JetThirdCore
