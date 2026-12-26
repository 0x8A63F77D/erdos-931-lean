module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType17Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType17Part1
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType17Part2
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType17Part3
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType17Part4

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT17List : localBlocks ⟨1, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0), (7,1), (8,0), (9,0)] := by decide +kernel
theorem thirdOpenT17 : typeCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT17List]
  simp only [List.all_cons, List.all_nil, thirdOpenT17B0, thirdOpenT17B1, thirdOpenT17B2, thirdOpenT17B3, thirdOpenT17B4, thirdOpenT17B5, thirdOpenT17B6, thirdOpenT17B7, thirdOpenT17B8, thirdOpenT17B9, thirdOpenT17B10, thirdOpenT17B11, thirdOpenT17B12, thirdOpenT17B13, thirdOpenT17B14, thirdOpenT17B15, thirdOpenT17B16, thirdOpenT17B17, thirdOpenT17B18, thirdOpenT17B19, thirdOpenT17B20, thirdOpenT17B21, thirdOpenT17B22, thirdOpenT17B23, thirdOpenT17B24, thirdOpenT17B25, thirdOpenT17B26, thirdOpenT17B27, thirdOpenT17B28, thirdOpenT17B29]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17

end Conjectures.Erdos.P931.JetThirdCore
