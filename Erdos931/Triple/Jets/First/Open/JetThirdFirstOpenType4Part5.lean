module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B13S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B13S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B13J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 12 firstOpenT4B13S0 firstOpenT4B13S12
theorem firstOpenT4B13S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B13J36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 12 firstOpenT4B13J24 firstOpenT4B13S24
theorem firstOpenT4B13S36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B13J41 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 5 firstOpenT4B13J36 firstOpenT4B13S36
theorem firstOpenT4B13 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 1 41 (by decide +kernel) firstOpenT4B13J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B13
theorem firstOpenT4B14S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B14S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B14J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 12 firstOpenT4B14S0 firstOpenT4B14S12
theorem firstOpenT4B14S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B14J31 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 7 firstOpenT4B14J24 firstOpenT4B14S24
theorem firstOpenT4B14 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 2 31 (by decide +kernel) firstOpenT4B14J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B14

end Conjectures.Erdos.P931.JetThirdCore
