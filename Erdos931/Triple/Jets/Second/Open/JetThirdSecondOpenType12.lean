module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType12Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT12List : localBlocks ⟨1, 0, 1, 3⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem secondOpenT12 : typeCheck secondOpenCachedGroups ⟨1, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondOpenT12List]
  simp only [List.all_cons, List.all_nil, secondOpenT12B0, secondOpenT12B1, secondOpenT12B2, secondOpenT12B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT12

end Conjectures.Erdos.P931.JetThirdCore
