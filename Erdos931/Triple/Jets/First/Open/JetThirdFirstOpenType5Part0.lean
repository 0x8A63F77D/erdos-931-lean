module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT5B0S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B0S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B0J24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 12 firstOpenT5B0S0 firstOpenT5B0S12
theorem firstOpenT5B0S24 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B0J36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 12 firstOpenT5B0J24 firstOpenT5B0S24
theorem firstOpenT5B0S36 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B0J41 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 5 firstOpenT5B0J36 firstOpenT5B0S36
theorem firstOpenT5B0 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 0 41 (by decide +kernel) firstOpenT5B0J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B0
theorem firstOpenT5B1S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B1S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B1J23 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 11 firstOpenT5B1S0 firstOpenT5B1S12
theorem firstOpenT5B1 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 1 23 (by decide +kernel) firstOpenT5B1J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B1
theorem firstOpenT5B2S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B2 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 2 11 (by decide +kernel) firstOpenT5B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B2
theorem firstOpenT5B3S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B3 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 3 4 (by decide +kernel) firstOpenT5B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B3
theorem firstOpenT5B4S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT5B4 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 2⟩ 0 4 1 (by decide +kernel) firstOpenT5B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5B4

end Conjectures.Erdos.P931.JetThirdCore
