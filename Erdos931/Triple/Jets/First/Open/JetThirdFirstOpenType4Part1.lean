module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B2S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B2S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B2J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 12 firstOpenT4B2S0 firstOpenT4B2S12
theorem firstOpenT4B2S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B2J36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 12 firstOpenT4B2J24 firstOpenT4B2S24
theorem firstOpenT4B2S36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B2J48 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 12 firstOpenT4B2J36 firstOpenT4B2S36
theorem firstOpenT4B2S48 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 48 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B2J53 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 53 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 5 firstOpenT4B2J48 firstOpenT4B2S48
theorem firstOpenT4B2 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 53 (by decide +kernel) firstOpenT4B2J53

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B2

end Conjectures.Erdos.P931.JetThirdCore
