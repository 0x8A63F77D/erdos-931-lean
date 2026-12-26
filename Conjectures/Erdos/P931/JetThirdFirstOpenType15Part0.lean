module
public import Conjectures.Erdos.P931.JetThirdFirstOpenCached
public import Conjectures.Erdos.P931.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT15B0S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 0 2 = true := by decide +kernel
theorem firstOpenT15B0 : blockCheck firstOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 3, 1⟩ 0 0 2 (by decide +kernel) firstOpenT15B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT15B0

end Conjectures.Erdos.P931.JetThirdCore
