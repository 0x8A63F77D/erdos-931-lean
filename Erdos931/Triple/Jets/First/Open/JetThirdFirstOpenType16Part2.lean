module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B2S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B2S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B2J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 12 firstOpenT16B2S0 firstOpenT16B2S12
theorem firstOpenT16B2S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B2J36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 12 firstOpenT16B2J24 firstOpenT16B2S24
theorem firstOpenT16B2S36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B2J41 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 5 firstOpenT16B2J36 firstOpenT16B2S36
theorem firstOpenT16B2 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 2 41 (by decide +kernel) firstOpenT16B2J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B2
theorem firstOpenT16B3S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B3S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B3J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 12 firstOpenT16B3S0 firstOpenT16B3S12
theorem firstOpenT16B3S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 24 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B3J31 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 31 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 7 firstOpenT16B3J24 firstOpenT16B3S24
theorem firstOpenT16B3 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 0 3 31 (by decide +kernel) firstOpenT16B3J31

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B3

end Conjectures.Erdos.P931.JetThirdCore
