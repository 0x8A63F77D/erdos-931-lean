module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B12S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B12S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B12J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 12 firstOpenT16B12S0 firstOpenT16B12S12
theorem firstOpenT16B12S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B12J36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 12 firstOpenT16B12J24 firstOpenT16B12S24
theorem firstOpenT16B12S36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B12J41 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 5 firstOpenT16B12J36 firstOpenT16B12S36
theorem firstOpenT16B12 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 1 41 (by decide +kernel) firstOpenT16B12J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B12
theorem firstOpenT16B13S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B13S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B13J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 12 firstOpenT16B13S0 firstOpenT16B13S12
theorem firstOpenT16B13S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B13J31 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 7 firstOpenT16B13J24 firstOpenT16B13S24
theorem firstOpenT16B13 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 1 2 31 (by decide +kernel) firstOpenT16B13J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B13

end Conjectures.Erdos.P931.JetThirdCore
