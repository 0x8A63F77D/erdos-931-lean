module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType9Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT9List : localBlocks ⟨0, 1, 2, 2⟩ = [(0,0), (0,1)] := by decide +kernel
theorem fourthOpenT9 : typeCheck fourthOpenCachedGroups ⟨0, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT9List]
  simp only [List.all_cons, List.all_nil, fourthOpenT9B0, fourthOpenT9B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT9

end Conjectures.Erdos.P931.JetThirdCore
