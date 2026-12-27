module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B14S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B14S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B14J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 11 firstOpenT16B14S0 firstOpenT16B14S12
theorem firstOpenT16B14 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 3 23 (by decide +kernel) firstOpenT16B14J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B14
theorem firstOpenT16B15S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B15S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B15J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 4 firstOpenT16B15S0 firstOpenT16B15S12
theorem firstOpenT16B15 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 4 16 (by decide +kernel) firstOpenT16B15J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B15
theorem firstOpenT16B16S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B16 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 5 11 (by decide +kernel) firstOpenT16B16S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B16
theorem firstOpenT16B17S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B17 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 6 7 (by decide +kernel) firstOpenT16B17S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B17
theorem firstOpenT16B18S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B18 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 7 4 (by decide +kernel) firstOpenT16B18S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B18
theorem firstOpenT16B19S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B19 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 8 2 (by decide +kernel) firstOpenT16B19S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B19
theorem firstOpenT16B20S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B20 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 9 1 (by decide +kernel) firstOpenT16B20S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B20

end Conjectures.Erdos.P931.JetThirdCore
