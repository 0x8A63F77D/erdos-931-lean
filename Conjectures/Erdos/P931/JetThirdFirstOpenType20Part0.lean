module
public import Conjectures.Erdos.P931.JetThirdFirstOpenCached
public import Conjectures.Erdos.P931.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT20B0S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 0 1 = true := by decide +kernel
theorem firstOpenT20B0 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 5⟩ 0 0 1 (by decide +kernel) firstOpenT20B0S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT20B0

end Conjectures.Erdos.P931.JetThirdCore
