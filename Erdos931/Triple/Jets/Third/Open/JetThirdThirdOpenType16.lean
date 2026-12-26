module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part1
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part2
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part3
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part4
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part5
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part6
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part7
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part8
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part9
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part10
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part11
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType16Part12

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16List : localBlocks ⟨1, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (7,0), (7,1), (7,2), (7,3), (8,0), (8,1), (8,2), (9,0), (9,1), (10,0)] := by decide +kernel
theorem thirdOpenT16 : typeCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT16List]
  simp only [List.all_cons, List.all_nil, thirdOpenT16B0, thirdOpenT16B1, thirdOpenT16B2, thirdOpenT16B3, thirdOpenT16B4, thirdOpenT16B5, thirdOpenT16B6, thirdOpenT16B7, thirdOpenT16B8, thirdOpenT16B9, thirdOpenT16B10, thirdOpenT16B11, thirdOpenT16B12, thirdOpenT16B13, thirdOpenT16B14, thirdOpenT16B15, thirdOpenT16B16, thirdOpenT16B17, thirdOpenT16B18, thirdOpenT16B19, thirdOpenT16B20, thirdOpenT16B21, thirdOpenT16B22, thirdOpenT16B23, thirdOpenT16B24, thirdOpenT16B25, thirdOpenT16B26, thirdOpenT16B27, thirdOpenT16B28, thirdOpenT16B29, thirdOpenT16B30, thirdOpenT16B31, thirdOpenT16B32, thirdOpenT16B33, thirdOpenT16B34, thirdOpenT16B35, thirdOpenT16B36, thirdOpenT16B37, thirdOpenT16B38, thirdOpenT16B39, thirdOpenT16B40, thirdOpenT16B41, thirdOpenT16B42, thirdOpenT16B43, thirdOpenT16B44, thirdOpenT16B45, thirdOpenT16B46, thirdOpenT16B47, thirdOpenT16B48, thirdOpenT16B49, thirdOpenT16B50, thirdOpenT16B51, thirdOpenT16B52, thirdOpenT16B53, thirdOpenT16B54, thirdOpenT16B55, thirdOpenT16B56, thirdOpenT16B57, thirdOpenT16B58, thirdOpenT16B59, thirdOpenT16B60, thirdOpenT16B61, thirdOpenT16B62, thirdOpenT16B63, thirdOpenT16B64, thirdOpenT16B65]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16

end Conjectures.Erdos.P931.JetThirdCore
