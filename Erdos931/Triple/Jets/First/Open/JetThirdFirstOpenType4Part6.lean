module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B15S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B15S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B15J23 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 11 firstOpenT4B15S0 firstOpenT4B15S12
theorem firstOpenT4B15 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 3 23 (by decide +kernel) firstOpenT4B15J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B15
theorem firstOpenT4B16S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B16S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B16J16 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 4 firstOpenT4B16S0 firstOpenT4B16S12
theorem firstOpenT4B16 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 4 16 (by decide +kernel) firstOpenT4B16J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B16
theorem firstOpenT4B17S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B17 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 5 11 (by decide +kernel) firstOpenT4B17S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B17
theorem firstOpenT4B18S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B18 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 6 7 (by decide +kernel) firstOpenT4B18S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B18
theorem firstOpenT4B19S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B19 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 7 4 (by decide +kernel) firstOpenT4B19S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B19
theorem firstOpenT4B20S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B20 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 8 2 (by decide +kernel) firstOpenT4B20S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B20
theorem firstOpenT4B21S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B21 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 9 1 (by decide +kernel) firstOpenT4B21S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B21

end Conjectures.Erdos.P931.JetThirdCore
