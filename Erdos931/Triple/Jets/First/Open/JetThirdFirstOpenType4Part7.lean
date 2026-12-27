module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B22S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B22S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B22J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 12 firstOpenT4B22S0 firstOpenT4B22S12
theorem firstOpenT4B22S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B22J31 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 7 firstOpenT4B22J24 firstOpenT4B22S24
theorem firstOpenT4B22 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 0 31 (by decide +kernel) firstOpenT4B22J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B22
theorem firstOpenT4B23S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B23S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B23J23 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 11 firstOpenT4B23S0 firstOpenT4B23S12
theorem firstOpenT4B23 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 1 23 (by decide +kernel) firstOpenT4B23J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B23
theorem firstOpenT4B24S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B24S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B24J16 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 4 firstOpenT4B24S0 firstOpenT4B24S12
theorem firstOpenT4B24 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 2 16 (by decide +kernel) firstOpenT4B24J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B24
theorem firstOpenT4B25S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B25 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 3 11 (by decide +kernel) firstOpenT4B25S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B25

end Conjectures.Erdos.P931.JetThirdCore
