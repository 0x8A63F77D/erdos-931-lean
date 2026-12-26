module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part1
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part2
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part3
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part4
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part5
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part6
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part7
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part8
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType4Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4List : localBlocks ⟨0, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1)] := by decide +kernel
theorem thirdOpenT4 : typeCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT4List]
  simp only [List.all_cons, List.all_nil, thirdOpenT4B0, thirdOpenT4B1, thirdOpenT4B2, thirdOpenT4B3, thirdOpenT4B4, thirdOpenT4B5, thirdOpenT4B6, thirdOpenT4B7, thirdOpenT4B8, thirdOpenT4B9, thirdOpenT4B10, thirdOpenT4B11, thirdOpenT4B12, thirdOpenT4B13, thirdOpenT4B14, thirdOpenT4B15, thirdOpenT4B16, thirdOpenT4B17, thirdOpenT4B18, thirdOpenT4B19, thirdOpenT4B20, thirdOpenT4B21, thirdOpenT4B22, thirdOpenT4B23, thirdOpenT4B24, thirdOpenT4B25, thirdOpenT4B26, thirdOpenT4B27, thirdOpenT4B28, thirdOpenT4B29, thirdOpenT4B30, thirdOpenT4B31, thirdOpenT4B32, thirdOpenT4B33, thirdOpenT4B34, thirdOpenT4B35, thirdOpenT4B36, thirdOpenT4B37, thirdOpenT4B38, thirdOpenT4B39, thirdOpenT4B40, thirdOpenT4B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4

end Conjectures.Erdos.P931.JetThirdCore
