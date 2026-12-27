module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B7S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B7S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B7J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 12 firstOpenT10B7S0 firstOpenT10B7S12
theorem firstOpenT10B7S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B7J36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 12 firstOpenT10B7J24 firstOpenT10B7S24
theorem firstOpenT10B7S36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B7J41 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 5 firstOpenT10B7J36 firstOpenT10B7S36
theorem firstOpenT10B7 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 41 (by decide +kernel) firstOpenT10B7J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B7
theorem firstOpenT10B8S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B8S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B8J23 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 11 firstOpenT10B8S0 firstOpenT10B8S12
theorem firstOpenT10B8 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 23 (by decide +kernel) firstOpenT10B8J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B8
theorem firstOpenT10B9S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B9 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 11 (by decide +kernel) firstOpenT10B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B9
theorem firstOpenT10B10S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B10 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 4 (by decide +kernel) firstOpenT10B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B10
theorem firstOpenT10B11S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B11 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 1 (by decide +kernel) firstOpenT10B11S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B11

end Conjectures.Erdos.P931.JetThirdCore
