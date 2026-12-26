module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType20Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT20List : localBlocks ⟨1, 1, 1, 5⟩ = [(0,0)] := by decide +kernel
theorem fourthOpenT20 : typeCheck fourthOpenCachedGroups ⟨1, 1, 1, 5⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT20List]
  simp only [List.all_cons, List.all_nil, fourthOpenT20B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT20

end Conjectures.Erdos.P931.JetThirdCore
