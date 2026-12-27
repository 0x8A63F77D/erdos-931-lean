module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B6S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B6S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B6J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 12 firstOpenT10B6S0 firstOpenT10B6S12
theorem firstOpenT10B6S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B6J36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 12 firstOpenT10B6J24 firstOpenT10B6S24
theorem firstOpenT10B6S36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B6J48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 12 firstOpenT10B6J36 firstOpenT10B6S36
theorem firstOpenT10B6S48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 48 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B6J60 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 12 firstOpenT10B6J48 firstOpenT10B6S48
theorem firstOpenT10B6S60 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 60 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B6J67 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 67 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 7 firstOpenT10B6J60 firstOpenT10B6S60
theorem firstOpenT10B6 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 0 67 (by decide +kernel) firstOpenT10B6J67

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B6

end Conjectures.Erdos.P931.JetThirdCore
