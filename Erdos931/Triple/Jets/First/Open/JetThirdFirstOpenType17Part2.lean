module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT17B5S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B5S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B5J24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 12 firstOpenT17B5S0 firstOpenT17B5S12
theorem firstOpenT17B5S24 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B5J36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 12 firstOpenT17B5J24 firstOpenT17B5S24
theorem firstOpenT17B5S36 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B5J41 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 5 firstOpenT17B5J36 firstOpenT17B5S36
theorem firstOpenT17B5 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 41 (by decide +kernel) firstOpenT17B5J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B5
theorem firstOpenT17B6S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B6S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B6J23 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 11 firstOpenT17B6S0 firstOpenT17B6S12
theorem firstOpenT17B6 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 23 (by decide +kernel) firstOpenT17B6J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B6
theorem firstOpenT17B7S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B7 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 11 (by decide +kernel) firstOpenT17B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B7
theorem firstOpenT17B8S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B8 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 4 (by decide +kernel) firstOpenT17B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B8
theorem firstOpenT17B9S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B9 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 1 (by decide +kernel) firstOpenT17B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B9

end Conjectures.Erdos.P931.JetThirdCore
