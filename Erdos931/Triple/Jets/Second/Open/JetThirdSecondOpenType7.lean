module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType7Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT7List : localBlocks ⟨0, 1, 1, 4⟩ = [(0,0), (1,0)] := by decide +kernel
theorem secondOpenT7 : typeCheck secondOpenCachedGroups ⟨0, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [secondOpenT7List]
  simp only [List.all_cons, List.all_nil, secondOpenT7B0, secondOpenT7B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT7

end Conjectures.Erdos.P931.JetThirdCore
