module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT19B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT19B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 7 (by decide +kernel) firstOpenT19B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT19B0
theorem firstOpenT19B1S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT19B1 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 4 (by decide +kernel) firstOpenT19B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT19B1
theorem firstOpenT19B2S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT19B2 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 2 (by decide +kernel) firstOpenT19B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT19B2
theorem firstOpenT19B3S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT19B3 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 1 (by decide +kernel) firstOpenT19B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT19B3

end Conjectures.Erdos.P931.JetThirdCore
