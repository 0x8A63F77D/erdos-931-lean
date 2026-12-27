module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT13B0S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B0S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B0J23 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 11 firstOpenT13B0S0 firstOpenT13B0S12
theorem firstOpenT13B0 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 23 (by decide +kernel) firstOpenT13B0J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B0
theorem firstOpenT13B1S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B1 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 11 (by decide +kernel) firstOpenT13B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B1
theorem firstOpenT13B2S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B2 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 4 (by decide +kernel) firstOpenT13B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B2
theorem firstOpenT13B3S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B3 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 1 (by decide +kernel) firstOpenT13B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B3
theorem firstOpenT13B4S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B4 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 11 (by decide +kernel) firstOpenT13B4S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B4
theorem firstOpenT13B5S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B5 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 4 (by decide +kernel) firstOpenT13B5S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B5
theorem firstOpenT13B6S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B6 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 1 (by decide +kernel) firstOpenT13B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B6
theorem firstOpenT13B7S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B7 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 4 (by decide +kernel) firstOpenT13B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B7
theorem firstOpenT13B8S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B8 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 1 (by decide +kernel) firstOpenT13B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B8
theorem firstOpenT13B9S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT13B9 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 1 (by decide +kernel) firstOpenT13B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13B9

end Conjectures.Erdos.P931.JetThirdCore
