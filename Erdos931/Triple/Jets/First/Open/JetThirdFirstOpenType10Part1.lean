module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B1S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B1S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B1J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 12 12 firstOpenT10B1S0 firstOpenT10B1S12
theorem firstOpenT10B1S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B1J36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 24 12 firstOpenT10B1J24 firstOpenT10B1S24
theorem firstOpenT10B1S36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B1J48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 36 12 firstOpenT10B1J36 firstOpenT10B1S36
theorem firstOpenT10B1S48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 48 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B1J53 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 53 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 48 5 firstOpenT10B1J48 firstOpenT10B1S48
theorem firstOpenT10B1 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 1 53 (by decide +kernel) firstOpenT10B1J53

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B1

end Conjectures.Erdos.P931.JetThirdCore
