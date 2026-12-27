module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B1S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B1S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B1J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 12 firstOpenT4B1S0 firstOpenT4B1S12
theorem firstOpenT4B1S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B1J36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 12 firstOpenT4B1J24 firstOpenT4B1S24
theorem firstOpenT4B1S36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B1J48 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 12 firstOpenT4B1J36 firstOpenT4B1S36
theorem firstOpenT4B1S48 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 48 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B1J60 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 12 firstOpenT4B1J48 firstOpenT4B1S48
theorem firstOpenT4B1S60 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 60 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B1J67 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 67 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 7 firstOpenT4B1J60 firstOpenT4B1S60
theorem firstOpenT4B1 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 1 67 (by decide +kernel) firstOpenT4B1J67

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B1

end Conjectures.Erdos.P931.JetThirdCore
