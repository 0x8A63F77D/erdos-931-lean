module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16B60S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B60 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 4 (by decide +kernel) firstOpenT16B60S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B60
theorem firstOpenT16B61S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B61 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 2 (by decide +kernel) firstOpenT16B61S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B61
theorem firstOpenT16B62S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B62 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 1 (by decide +kernel) firstOpenT16B62S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B62
theorem firstOpenT16B63S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B63 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 2 (by decide +kernel) firstOpenT16B63S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B63
theorem firstOpenT16B64S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B64 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 1 (by decide +kernel) firstOpenT16B64S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B64
theorem firstOpenT16B65S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT16B65 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 1 (by decide +kernel) firstOpenT16B65S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16B65

end Conjectures.Erdos.P931.JetThirdCore
