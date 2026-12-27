module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT11B6S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B6 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 11 (by decide +kernel) firstOpenT11B6S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B6
theorem firstOpenT11B7S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B7 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 1 (by decide +kernel) firstOpenT11B7S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B7
theorem firstOpenT11B8S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B8 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 7 (by decide +kernel) firstOpenT11B8S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B8
theorem firstOpenT11B9S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B9 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 4 (by decide +kernel) firstOpenT11B9S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B9
theorem firstOpenT11B10S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B10 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 2 (by decide +kernel) firstOpenT11B10S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B10
theorem firstOpenT11B11S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT11B11 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 1 (by decide +kernel) firstOpenT11B11S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11B11

end Conjectures.Erdos.P931.JetThirdCore
