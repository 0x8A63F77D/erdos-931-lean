module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType6Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT6List : localBlocks ⟨0, 1, 1, 3⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0)] := by decide +kernel
theorem secondOpenT6 : typeCheck secondOpenCachedGroups ⟨0, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondOpenT6List]
  simp only [List.all_cons, List.all_nil, secondOpenT6B0, secondOpenT6B1, secondOpenT6B2, secondOpenT6B3, secondOpenT6B4]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT6

end Conjectures.Erdos.P931.JetThirdCore
