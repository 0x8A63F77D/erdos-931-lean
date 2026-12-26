module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType13Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT13List : localBlocks ⟨1, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)] := by decide +kernel
theorem fourthOpenT13 : typeCheck fourthOpenCachedGroups ⟨1, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT13List]
  simp only [List.all_cons, List.all_nil, fourthOpenT13B0, fourthOpenT13B1, fourthOpenT13B2, fourthOpenT13B3, fourthOpenT13B4, fourthOpenT13B5, fourthOpenT13B6, fourthOpenT13B7, fourthOpenT13B8, fourthOpenT13B9]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT13

end Conjectures.Erdos.P931.JetThirdCore
