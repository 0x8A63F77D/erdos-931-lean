module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType0Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType0Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT0List : localBlocks ⟨0, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem fourthOpenT0 : typeCheck fourthOpenCachedGroups ⟨0, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT0List]
  simp only [List.all_cons, List.all_nil, fourthOpenT0B0, fourthOpenT0B1, fourthOpenT0B2, fourthOpenT0B3, fourthOpenT0B4, fourthOpenT0B5, fourthOpenT0B6, fourthOpenT0B7, fourthOpenT0B8, fourthOpenT0B9, fourthOpenT0B10, fourthOpenT0B11, fourthOpenT0B12, fourthOpenT0B13, fourthOpenT0B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT0

end Conjectures.Erdos.P931.JetThirdCore
