module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT21B4S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B4 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 7 (by decide +kernel) firstOpenT21B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B4
theorem firstOpenT21B5S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B5 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 4 (by decide +kernel) firstOpenT21B5S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B5
theorem firstOpenT21B6S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B6 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 2 (by decide +kernel) firstOpenT21B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B6
theorem firstOpenT21B7S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B7 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 1 (by decide +kernel) firstOpenT21B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B7
theorem firstOpenT21B8S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B8S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B8J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 4 firstOpenT21B8S0 firstOpenT21B8S12
theorem firstOpenT21B8 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 16 (by decide +kernel) firstOpenT21B8J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B8
theorem firstOpenT21B9S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B9 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 11 (by decide +kernel) firstOpenT21B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B9
theorem firstOpenT21B10S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B10 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 7 (by decide +kernel) firstOpenT21B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B10
theorem firstOpenT21B11S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B11 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 4 (by decide +kernel) firstOpenT21B11S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B11
theorem firstOpenT21B12S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B12 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 2 (by decide +kernel) firstOpenT21B12S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B12
theorem firstOpenT21B13S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B13 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 1 (by decide +kernel) firstOpenT21B13S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B13
theorem firstOpenT21B14S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B14 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 7 (by decide +kernel) firstOpenT21B14S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B14
theorem firstOpenT21B15S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B15 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 4 (by decide +kernel) firstOpenT21B15S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B15
theorem firstOpenT21B16S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B16 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 2 (by decide +kernel) firstOpenT21B16S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B16
theorem firstOpenT21B17S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B17 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 1 (by decide +kernel) firstOpenT21B17S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B17
theorem firstOpenT21B18S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B18 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 2 (by decide +kernel) firstOpenT21B18S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B18
theorem firstOpenT21B19S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT21B19 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 1 (by decide +kernel) firstOpenT21B19S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21B19

end Conjectures.Erdos.P931.JetThirdCore
