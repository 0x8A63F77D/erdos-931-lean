module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT12B0S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT12B0 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 0 0 7 (by decide +kernel) firstOpenT12B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT12B0
theorem firstOpenT12B1S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT12B1 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 1 0 4 (by decide +kernel) firstOpenT12B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT12B1
theorem firstOpenT12B2S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT12B2 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 2 0 2 (by decide +kernel) firstOpenT12B2S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT12B2
theorem firstOpenT12B3S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT12B3 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 3⟩ 3 0 1 (by decide +kernel) firstOpenT12B3S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT12B3

end Conjectures.Erdos.P931.JetThirdCore
