module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B0S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B0J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 12 firstOpenT16B0S0 firstOpenT16B0S12
theorem firstOpenT16B0S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B0J36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 12 firstOpenT16B0J24 firstOpenT16B0S24
theorem firstOpenT16B0S36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B0J48 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 12 firstOpenT16B0J36 firstOpenT16B0S36
theorem firstOpenT16B0S48 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B0J60 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 12 firstOpenT16B0J48 firstOpenT16B0S48
theorem firstOpenT16B0S60 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 60 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B0J67 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 67 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 7 firstOpenT16B0J60 firstOpenT16B0S60
theorem firstOpenT16B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 0 67 (by decide +kernel) firstOpenT16B0J67

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B0

end Conjectures.Erdos.P931.JetThirdCore
