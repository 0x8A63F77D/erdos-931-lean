module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT22B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT22B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 0 4 (by decide +kernel) firstOpenT22B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT22B0
theorem firstOpenT22B1S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT22B1 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 0 1 1 (by decide +kernel) firstOpenT22B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT22B1
theorem firstOpenT22B2S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT22B2 : blockCheck firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 2, 2⟩ 1 0 1 (by decide +kernel) firstOpenT22B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT22B2

end Conjectures.Erdos.P931.JetThirdCore
