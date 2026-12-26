module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType9Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT9List : localBlocks ⟨0, 1, 2, 2⟩ = [(0,0), (0,1)] := by decide +kernel
theorem secondOpenT9 : typeCheck secondOpenCachedGroups ⟨0, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [secondOpenT9List]
  simp only [List.all_cons, List.all_nil, secondOpenT9B0, secondOpenT9B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT9

end Conjectures.Erdos.P931.JetThirdCore
