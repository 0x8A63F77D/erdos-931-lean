module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType19Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT19List : localBlocks ⟨1, 1, 1, 4⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem fourthOpenT19 : typeCheck fourthOpenCachedGroups ⟨1, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT19List]
  simp only [List.all_cons, List.all_nil, fourthOpenT19B0, fourthOpenT19B1, fourthOpenT19B2, fourthOpenT19B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT19

end Conjectures.Erdos.P931.JetThirdCore
