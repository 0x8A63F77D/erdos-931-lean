module
public import Conjectures.Erdos.P931.JetThirdThirdOpenCached
public import Conjectures.Erdos.P931.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT23B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 0 2 = true := by decide +kernel
theorem thirdOpenT23B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 3⟩ 0 0 2 (by decide +kernel) thirdOpenT23B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT23B0

end Conjectures.Erdos.P931.JetThirdCore
