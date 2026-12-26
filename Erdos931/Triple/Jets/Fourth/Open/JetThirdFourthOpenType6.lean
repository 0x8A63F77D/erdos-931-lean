module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType6Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT6List : localBlocks ⟨0, 1, 1, 3⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0)] := by decide +kernel
theorem fourthOpenT6 : typeCheck fourthOpenCachedGroups ⟨0, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT6List]
  simp only [List.all_cons, List.all_nil, fourthOpenT6B0, fourthOpenT6B1, fourthOpenT6B2, fourthOpenT6B3, fourthOpenT6B4]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT6

end Conjectures.Erdos.P931.JetThirdCore
