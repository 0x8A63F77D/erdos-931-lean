module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT1B0S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT1B0S12 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT1B0J23 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 11 firstOpenT1B0S0 firstOpenT1B0S12
theorem firstOpenT1B0 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 0 23 (by decide +kernel) firstOpenT1B0J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT1B0
theorem firstOpenT1B1S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT1B1 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 0 1 4 (by decide +kernel) firstOpenT1B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT1B1
theorem firstOpenT1B2S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT1B2 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 0 11 (by decide +kernel) firstOpenT1B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT1B2
theorem firstOpenT1B3S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT1B3 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 1 1 1 (by decide +kernel) firstOpenT1B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT1B3
theorem firstOpenT1B4S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT1B4 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 2 0 4 (by decide +kernel) firstOpenT1B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT1B4
theorem firstOpenT1B5S0 : blockSlice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT1B5 : blockCheck firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨0, 0, 1, 2⟩ 3 0 1 (by decide +kernel) firstOpenT1B5S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT1B5

end Conjectures.Erdos.P931.JetThirdCore
