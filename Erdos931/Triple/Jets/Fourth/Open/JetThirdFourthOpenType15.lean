module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType15Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT15List : localBlocks ⟨1, 0, 3, 1⟩ = [(0,0)] := by decide +kernel
theorem fourthOpenT15 : typeCheck fourthOpenCachedGroups ⟨1, 0, 3, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT15List]
  simp only [List.all_cons, List.all_nil, fourthOpenT15B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT15

end Conjectures.Erdos.P931.JetThirdCore
