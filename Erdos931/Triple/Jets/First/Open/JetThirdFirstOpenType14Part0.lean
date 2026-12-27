module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT14B0S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT14B0 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 2⟩ 0 0 4 (by decide +kernel) firstOpenT14B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT14B0
theorem firstOpenT14B1S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT14B1 : blockCheck firstOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 2, 2⟩ 1 0 1 (by decide +kernel) firstOpenT14B1S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT14B1

end Conjectures.Erdos.P931.JetThirdCore
