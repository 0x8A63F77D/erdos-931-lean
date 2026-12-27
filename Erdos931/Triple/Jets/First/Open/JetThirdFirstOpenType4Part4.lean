module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B12S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B12S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B12J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 12 firstOpenT4B12S0 firstOpenT4B12S12
theorem firstOpenT4B12S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B12J36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 12 firstOpenT4B12J24 firstOpenT4B12S24
theorem firstOpenT4B12S36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B12J48 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 12 firstOpenT4B12J36 firstOpenT4B12S36
theorem firstOpenT4B12S48 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B12J53 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 5 firstOpenT4B12J48 firstOpenT4B12S48
theorem firstOpenT4B12 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 1 0 53 (by decide +kernel) firstOpenT4B12J53

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B12

end Conjectures.Erdos.P931.JetThirdCore
