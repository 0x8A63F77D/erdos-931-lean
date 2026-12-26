module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType11Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType11Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT11List : localBlocks ⟨1, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0), (7,0)] := by decide +kernel
theorem fourthOpenT11 : typeCheck fourthOpenCachedGroups ⟨1, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT11List]
  simp only [List.all_cons, List.all_nil, fourthOpenT11B0, fourthOpenT11B1, fourthOpenT11B2, fourthOpenT11B3, fourthOpenT11B4, fourthOpenT11B5, fourthOpenT11B6, fourthOpenT11B7, fourthOpenT11B8, fourthOpenT11B9, fourthOpenT11B10, fourthOpenT11B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT11

end Conjectures.Erdos.P931.JetThirdCore
