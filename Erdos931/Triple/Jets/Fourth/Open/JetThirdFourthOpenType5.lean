module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType5Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType5Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT5List : localBlocks ⟨0, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem fourthOpenT5 : typeCheck fourthOpenCachedGroups ⟨0, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT5List]
  simp only [List.all_cons, List.all_nil, fourthOpenT5B0, fourthOpenT5B1, fourthOpenT5B2, fourthOpenT5B3, fourthOpenT5B4, fourthOpenT5B5, fourthOpenT5B6, fourthOpenT5B7, fourthOpenT5B8, fourthOpenT5B9, fourthOpenT5B10, fourthOpenT5B11, fourthOpenT5B12, fourthOpenT5B13, fourthOpenT5B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT5

end Conjectures.Erdos.P931.JetThirdCore
