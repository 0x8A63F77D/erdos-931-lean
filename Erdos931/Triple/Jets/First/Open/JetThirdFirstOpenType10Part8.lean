module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B22S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B22S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B22J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 12 firstOpenT10B22S0 firstOpenT10B22S12
theorem firstOpenT10B22S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B22J31 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 7 firstOpenT10B22J24 firstOpenT10B22S24
theorem firstOpenT10B22 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 31 (by decide +kernel) firstOpenT10B22J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B22
theorem firstOpenT10B23S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B23S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B23J16 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 4 firstOpenT10B23S0 firstOpenT10B23S12
theorem firstOpenT10B23 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 16 (by decide +kernel) firstOpenT10B23J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B23
theorem firstOpenT10B24S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B24 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 7 (by decide +kernel) firstOpenT10B24S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B24
theorem firstOpenT10B25S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B25 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 2 (by decide +kernel) firstOpenT10B25S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B25
theorem firstOpenT10B26S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B26S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B26J23 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 11 firstOpenT10B26S0 firstOpenT10B26S12
theorem firstOpenT10B26 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 23 (by decide +kernel) firstOpenT10B26J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B26

end Conjectures.Erdos.P931.JetThirdCore
