module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part1
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part2
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part3
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part4
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part5
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part6
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part7
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part8
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType4Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4List : localBlocks ⟨0, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1)] := by decide +kernel
theorem secondOpenT4 : typeCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT4List]
  simp only [List.all_cons, List.all_nil, secondOpenT4B0, secondOpenT4B1, secondOpenT4B2, secondOpenT4B3, secondOpenT4B4, secondOpenT4B5, secondOpenT4B6, secondOpenT4B7, secondOpenT4B8, secondOpenT4B9, secondOpenT4B10, secondOpenT4B11, secondOpenT4B12, secondOpenT4B13, secondOpenT4B14, secondOpenT4B15, secondOpenT4B16, secondOpenT4B17, secondOpenT4B18, secondOpenT4B19, secondOpenT4B20, secondOpenT4B21, secondOpenT4B22, secondOpenT4B23, secondOpenT4B24, secondOpenT4B25, secondOpenT4B26, secondOpenT4B27, secondOpenT4B28, secondOpenT4B29, secondOpenT4B30, secondOpenT4B31, secondOpenT4B32, secondOpenT4B33, secondOpenT4B34, secondOpenT4B35, secondOpenT4B36, secondOpenT4B37, secondOpenT4B38, secondOpenT4B39, secondOpenT4B40, secondOpenT4B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4

end Conjectures.Erdos.P931.JetThirdCore
