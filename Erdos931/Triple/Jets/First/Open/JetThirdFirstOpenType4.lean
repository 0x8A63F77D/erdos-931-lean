module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockB
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part1
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part2
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part3
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part4
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part5
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part6
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part7
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType4Part8
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT4List : localBlocks ⟨0, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1)] := by decide +kernel

theorem firstOpenT4 : typeCheck firstOpenCachedGroups ⟨0, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT4List]
  simp only [List.all_cons, List.all_nil, firstBlockBCheck, firstOpenT4B1, firstOpenT4B2, firstOpenT4B3, firstOpenT4B4, firstOpenT4B5, firstOpenT4B6, firstOpenT4B7, firstOpenT4B8, firstOpenT4B9, firstOpenT4B10, firstOpenT4B11, firstOpenT4B12, firstOpenT4B13, firstOpenT4B14, firstOpenT4B15, firstOpenT4B16, firstOpenT4B17, firstOpenT4B18, firstOpenT4B19, firstOpenT4B20, firstOpenT4B21, firstOpenT4B22, firstOpenT4B23, firstOpenT4B24, firstOpenT4B25, firstOpenT4B26, firstOpenT4B27, firstOpenT4B28, firstOpenT4B29, firstOpenT4B30, firstOpenT4B31, firstOpenT4B32, firstOpenT4B33, firstOpenT4B34, firstOpenT4B35, firstOpenT4B36, firstOpenT4B37, firstOpenT4B38, firstOpenT4B39, firstOpenT4B40, firstOpenT4B41]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT4
