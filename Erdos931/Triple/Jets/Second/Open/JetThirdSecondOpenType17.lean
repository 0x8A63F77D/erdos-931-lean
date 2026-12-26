module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType17Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType17Part1
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType17Part2
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType17Part3
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType17Part4

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT17List : localBlocks ⟨1, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (1,4), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (6,0), (6,1), (7,0), (7,1), (8,0), (9,0)] := by decide +kernel
theorem secondOpenT17 : typeCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondOpenT17List]
  simp only [List.all_cons, List.all_nil, secondOpenT17B0, secondOpenT17B1, secondOpenT17B2, secondOpenT17B3, secondOpenT17B4, secondOpenT17B5, secondOpenT17B6, secondOpenT17B7, secondOpenT17B8, secondOpenT17B9, secondOpenT17B10, secondOpenT17B11, secondOpenT17B12, secondOpenT17B13, secondOpenT17B14, secondOpenT17B15, secondOpenT17B16, secondOpenT17B17, secondOpenT17B18, secondOpenT17B19, secondOpenT17B20, secondOpenT17B21, secondOpenT17B22, secondOpenT17B23, secondOpenT17B24, secondOpenT17B25, secondOpenT17B26, secondOpenT17B27, secondOpenT17B28, secondOpenT17B29]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17

end Conjectures.Erdos.P931.JetThirdCore
