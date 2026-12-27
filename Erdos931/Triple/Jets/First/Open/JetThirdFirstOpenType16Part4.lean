module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B11S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B11S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B11J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 12 firstOpenT16B11S0 firstOpenT16B11S12
theorem firstOpenT16B11S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B11J36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 12 firstOpenT16B11J24 firstOpenT16B11S24
theorem firstOpenT16B11S36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B11J48 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 12 firstOpenT16B11J36 firstOpenT16B11S36
theorem firstOpenT16B11S48 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B11J53 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 5 firstOpenT16B11J48 firstOpenT16B11S48
theorem firstOpenT16B11 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 0 53 (by decide +kernel) firstOpenT16B11J53

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B11

end Conjectures.Erdos.P931.JetThirdCore
