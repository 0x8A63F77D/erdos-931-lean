module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B30S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B30S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B30J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 12 firstOpenT16B30S0 firstOpenT16B30S12
theorem firstOpenT16B30S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B30J31 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 7 firstOpenT16B30J24 firstOpenT16B30S24
theorem firstOpenT16B30 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 0 31 (by decide +kernel) firstOpenT16B30J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B30
theorem firstOpenT16B31S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B31S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B31J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 11 firstOpenT16B31S0 firstOpenT16B31S12
theorem firstOpenT16B31 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 1 23 (by decide +kernel) firstOpenT16B31J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B31
theorem firstOpenT16B32S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B32S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B32J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 4 firstOpenT16B32S0 firstOpenT16B32S12
theorem firstOpenT16B32 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 2 16 (by decide +kernel) firstOpenT16B32J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B32
theorem firstOpenT16B33S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B33 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 3 11 (by decide +kernel) firstOpenT16B33S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B33

end Conjectures.Erdos.P931.JetThirdCore
