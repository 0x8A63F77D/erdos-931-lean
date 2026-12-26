module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType17Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType17Part1
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType17Part2
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType17Part3
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType17Part4

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT17List : localBlocks ⟨1, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0), (7,1), (8,0), (9,0)] := by decide +kernel
theorem fourthOpenT17 : typeCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT17List]
  simp only [List.all_cons, List.all_nil, fourthOpenT17B0, fourthOpenT17B1, fourthOpenT17B2, fourthOpenT17B3, fourthOpenT17B4, fourthOpenT17B5, fourthOpenT17B6, fourthOpenT17B7, fourthOpenT17B8, fourthOpenT17B9, fourthOpenT17B10, fourthOpenT17B11, fourthOpenT17B12, fourthOpenT17B13, fourthOpenT17B14, fourthOpenT17B15, fourthOpenT17B16, fourthOpenT17B17, fourthOpenT17B18, fourthOpenT17B19, fourthOpenT17B20, fourthOpenT17B21, fourthOpenT17B22, fourthOpenT17B23, fourthOpenT17B24, fourthOpenT17B25, fourthOpenT17B26, fourthOpenT17B27, fourthOpenT17B28, fourthOpenT17B29]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17

end Conjectures.Erdos.P931.JetThirdCore
