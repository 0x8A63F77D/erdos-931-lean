module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B0S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B0S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B0J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 12 firstOpenT10B0S0 firstOpenT10B0S12
theorem firstOpenT10B0S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B0J36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 12 firstOpenT10B0J24 firstOpenT10B0S24
theorem firstOpenT10B0S36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B0J48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 12 firstOpenT10B0J36 firstOpenT10B0S36
theorem firstOpenT10B0S48 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 48 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B0J60 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 12 firstOpenT10B0J48 firstOpenT10B0S48
theorem firstOpenT10B0S60 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 60 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B0J72 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 12 firstOpenT10B0J60 firstOpenT10B0S60
theorem firstOpenT10B0S72 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 72 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B0J83 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 11 firstOpenT10B0J72 firstOpenT10B0S72
theorem firstOpenT10B0 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 83 (by decide +kernel) firstOpenT10B0J83

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B0

end Conjectures.Erdos.P931.JetThirdCore
