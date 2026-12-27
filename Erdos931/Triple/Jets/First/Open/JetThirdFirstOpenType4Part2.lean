module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4B3S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B3S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B3J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 12 firstOpenT4B3S0 firstOpenT4B3S12
theorem firstOpenT4B3S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B3J36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 12 firstOpenT4B3J24 firstOpenT4B3S24
theorem firstOpenT4B3S36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B3J41 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 5 firstOpenT4B3J36 firstOpenT4B3S36
theorem firstOpenT4B3 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 41 (by decide +kernel) firstOpenT4B3J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B3
theorem firstOpenT4B4S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B4S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B4J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 12 firstOpenT4B4S0 firstOpenT4B4S12
theorem firstOpenT4B4S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT4B4J31 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 7 firstOpenT4B4J24 firstOpenT4B4S24
theorem firstOpenT4B4 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 31 (by decide +kernel) firstOpenT4B4J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4B4

end Conjectures.Erdos.P931.JetThirdCore
