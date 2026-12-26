module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType3Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT3List : localBlocks ⟨0, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (1,0)] := by decide +kernel
theorem secondOpenT3 : typeCheck secondOpenCachedGroups ⟨0, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT3List]
  simp only [List.all_cons, List.all_nil, secondOpenT3B0, secondOpenT3B1, secondOpenT3B2, secondOpenT3B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT3

end Conjectures.Erdos.P931.JetThirdCore
