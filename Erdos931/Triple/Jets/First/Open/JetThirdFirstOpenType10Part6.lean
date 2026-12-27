module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B13S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B13S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B13J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 12 firstOpenT10B13S0 firstOpenT10B13S12
theorem firstOpenT10B13S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B13J31 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 7 firstOpenT10B13J24 firstOpenT10B13S24
theorem firstOpenT10B13 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 31 (by decide +kernel) firstOpenT10B13J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B13
theorem firstOpenT10B14S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B14S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B14J16 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 4 firstOpenT10B14S0 firstOpenT10B14S12
theorem firstOpenT10B14 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 16 (by decide +kernel) firstOpenT10B14J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B14
theorem firstOpenT10B15S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B15 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 7 (by decide +kernel) firstOpenT10B15S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B15
theorem firstOpenT10B16S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B16 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 2 (by decide +kernel) firstOpenT10B16S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B16

end Conjectures.Erdos.P931.JetThirdCore
