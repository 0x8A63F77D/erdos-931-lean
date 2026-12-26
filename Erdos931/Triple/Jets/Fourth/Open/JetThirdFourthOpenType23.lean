module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType23Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT23List : localBlocks ⟨1, 1, 2, 3⟩ = [(0,0)] := by decide +kernel
theorem fourthOpenT23 : typeCheck fourthOpenCachedGroups ⟨1, 1, 2, 3⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT23List]
  simp only [List.all_cons, List.all_nil, fourthOpenT23B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT23

end Conjectures.Erdos.P931.JetThirdCore
