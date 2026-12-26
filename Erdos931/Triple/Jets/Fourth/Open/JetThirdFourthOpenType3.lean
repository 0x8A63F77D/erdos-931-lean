module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType3Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT3List : localBlocks ⟨0, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (1,0)] := by decide +kernel
theorem fourthOpenT3 : typeCheck fourthOpenCachedGroups ⟨0, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT3List]
  simp only [List.all_cons, List.all_nil, fourthOpenT3B0, fourthOpenT3B1, fourthOpenT3B2, fourthOpenT3B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT3

end Conjectures.Erdos.P931.JetThirdCore
