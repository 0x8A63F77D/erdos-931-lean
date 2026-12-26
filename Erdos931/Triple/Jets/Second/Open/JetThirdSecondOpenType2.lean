module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType2Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT2List : localBlocks ⟨0, 0, 1, 3⟩ = [(0,0), (1,0)] := by decide +kernel
theorem secondOpenT2 : typeCheck secondOpenCachedGroups ⟨0, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondOpenT2List]
  simp only [List.all_cons, List.all_nil, secondOpenT2B0, secondOpenT2B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT2

end Conjectures.Erdos.P931.JetThirdCore
