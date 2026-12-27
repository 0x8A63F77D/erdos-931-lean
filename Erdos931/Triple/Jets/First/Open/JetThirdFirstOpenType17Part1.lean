module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT17B1S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B1S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B1J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 12 firstOpenT17B1S0 firstOpenT17B1S12
theorem firstOpenT17B1S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B1J31 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 7 firstOpenT17B1J24 firstOpenT17B1S24
theorem firstOpenT17B1 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 31 (by decide +kernel) firstOpenT17B1J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B1
theorem firstOpenT17B2S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B2S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B2J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 4 firstOpenT17B2S0 firstOpenT17B2S12
theorem firstOpenT17B2 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 16 (by decide +kernel) firstOpenT17B2J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B2
theorem firstOpenT17B3S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B3 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 7 (by decide +kernel) firstOpenT17B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B3
theorem firstOpenT17B4S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B4 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 2 (by decide +kernel) firstOpenT17B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B4

end Conjectures.Erdos.P931.JetThirdCore
