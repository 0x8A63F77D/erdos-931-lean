module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part1
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part2
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part3
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part4
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part5
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part6
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part7
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part8
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType4Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4List : localBlocks ⟨0, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1)] := by decide +kernel
theorem fourthOpenT4 : typeCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT4List]
  simp only [List.all_cons, List.all_nil, fourthOpenT4B0, fourthOpenT4B1, fourthOpenT4B2, fourthOpenT4B3, fourthOpenT4B4, fourthOpenT4B5, fourthOpenT4B6, fourthOpenT4B7, fourthOpenT4B8, fourthOpenT4B9, fourthOpenT4B10, fourthOpenT4B11, fourthOpenT4B12, fourthOpenT4B13, fourthOpenT4B14, fourthOpenT4B15, fourthOpenT4B16, fourthOpenT4B17, fourthOpenT4B18, fourthOpenT4B19, fourthOpenT4B20, fourthOpenT4B21, fourthOpenT4B22, fourthOpenT4B23, fourthOpenT4B24, fourthOpenT4B25, fourthOpenT4B26, fourthOpenT4B27, fourthOpenT4B28, fourthOpenT4B29, fourthOpenT4B30, fourthOpenT4B31, fourthOpenT4B32, fourthOpenT4B33, fourthOpenT4B34, fourthOpenT4B35, fourthOpenT4B36, fourthOpenT4B37, fourthOpenT4B38, fourthOpenT4B39, fourthOpenT4B40, fourthOpenT4B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4

end Conjectures.Erdos.P931.JetThirdCore
