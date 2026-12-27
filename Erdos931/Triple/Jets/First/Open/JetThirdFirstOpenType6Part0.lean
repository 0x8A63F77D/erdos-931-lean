module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT6B0S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT6B0S12 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT6B0J16 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 4 firstOpenT6B0S0 firstOpenT6B0S12
theorem firstOpenT6B0 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 0 16 (by decide +kernel) firstOpenT6B0J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT6B0
theorem firstOpenT6B1S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT6B1 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 0 1 4 (by decide +kernel) firstOpenT6B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT6B1
theorem firstOpenT6B2S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT6B2 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 0 7 (by decide +kernel) firstOpenT6B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT6B2
theorem firstOpenT6B3S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT6B3 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 1 1 1 (by decide +kernel) firstOpenT6B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT6B3
theorem firstOpenT6B4S0 : blockSlice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT6B4 : blockCheck firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 1, 1, 3⟩ 2 0 2 (by decide +kernel) firstOpenT6B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT6B4

end Conjectures.Erdos.P931.JetThirdCore
