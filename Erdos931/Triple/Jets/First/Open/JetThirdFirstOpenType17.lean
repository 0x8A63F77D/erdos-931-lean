module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType17Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType17Part1
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType17Part2
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType17Part3
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType17Part4
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT17List : localBlocks ⟨1, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0), (7,1), (8,0), (9,0)] := by decide +kernel

theorem firstOpenT17 : typeCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstOpenT17List]
  simp only [List.all_cons, List.all_nil, firstOpenT17B0, firstOpenT17B1, firstOpenT17B2, firstOpenT17B3, firstOpenT17B4, firstOpenT17B5, firstOpenT17B6, firstOpenT17B7, firstOpenT17B8, firstOpenT17B9, firstOpenT17B10, firstOpenT17B11, firstOpenT17B12, firstOpenT17B13, firstOpenT17B14, firstOpenT17B15, firstOpenT17B16, firstOpenT17B17, firstOpenT17B18, firstOpenT17B19, firstOpenT17B20, firstOpenT17B21, firstOpenT17B22, firstOpenT17B23, firstOpenT17B24, firstOpenT17B25, firstOpenT17B26, firstOpenT17B27, firstOpenT17B28, firstOpenT17B29]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17
