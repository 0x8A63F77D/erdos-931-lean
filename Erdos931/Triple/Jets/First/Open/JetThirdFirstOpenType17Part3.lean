module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT17B10S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B10S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B10J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 12 firstOpenT17B10S0 firstOpenT17B10S12
theorem firstOpenT17B10S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B10J31 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 7 firstOpenT17B10J24 firstOpenT17B10S24
theorem firstOpenT17B10 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 31 (by decide +kernel) firstOpenT17B10J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B10
theorem firstOpenT17B11S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B11S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B11J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 4 firstOpenT17B11S0 firstOpenT17B11S12
theorem firstOpenT17B11 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 16 (by decide +kernel) firstOpenT17B11J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B11
theorem firstOpenT17B12S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B12 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 7 (by decide +kernel) firstOpenT17B12S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B12
theorem firstOpenT17B13S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B13 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 2 (by decide +kernel) firstOpenT17B13S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B13
theorem firstOpenT17B14S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B14S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B14J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 11 firstOpenT17B14S0 firstOpenT17B14S12
theorem firstOpenT17B14 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 23 (by decide +kernel) firstOpenT17B14J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B14

end Conjectures.Erdos.P931.JetThirdCore
