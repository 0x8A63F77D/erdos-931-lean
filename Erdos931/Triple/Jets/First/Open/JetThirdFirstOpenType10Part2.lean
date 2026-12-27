module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B2S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B2S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B2J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 12 firstOpenT10B2S0 firstOpenT10B2S12
theorem firstOpenT10B2S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B2J31 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 7 firstOpenT10B2J24 firstOpenT10B2S24
theorem firstOpenT10B2 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 31 (by decide +kernel) firstOpenT10B2J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B2
theorem firstOpenT10B3S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B3S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B3J16 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 4 firstOpenT10B3S0 firstOpenT10B3S12
theorem firstOpenT10B3 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 16 (by decide +kernel) firstOpenT10B3J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B3
theorem firstOpenT10B4S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B4 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 7 (by decide +kernel) firstOpenT10B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B4
theorem firstOpenT10B5S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B5 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 2 (by decide +kernel) firstOpenT10B5S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B5

end Conjectures.Erdos.P931.JetThirdCore
