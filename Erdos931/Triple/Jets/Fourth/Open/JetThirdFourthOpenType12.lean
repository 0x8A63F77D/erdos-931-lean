module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType12Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT12List : localBlocks ⟨1, 0, 1, 3⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem fourthOpenT12 : typeCheck fourthOpenCachedGroups ⟨1, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT12List]
  simp only [List.all_cons, List.all_nil, fourthOpenT12B0, fourthOpenT12B1, fourthOpenT12B2, fourthOpenT12B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT12

end Conjectures.Erdos.P931.JetThirdCore
