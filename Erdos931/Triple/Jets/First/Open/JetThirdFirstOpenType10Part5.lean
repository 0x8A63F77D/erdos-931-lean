module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B12S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B12S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B12J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 12 firstOpenT10B12S0 firstOpenT10B12S12
theorem firstOpenT10B12S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B12J36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 12 firstOpenT10B12J24 firstOpenT10B12S24
theorem firstOpenT10B12S36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B12J48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 12 firstOpenT10B12J36 firstOpenT10B12S36
theorem firstOpenT10B12S48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 48 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B12J53 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 53 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 5 firstOpenT10B12J48 firstOpenT10B12S48
theorem firstOpenT10B12 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 53 (by decide +kernel) firstOpenT10B12J53

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B12

end Conjectures.Erdos.P931.JetThirdCore
