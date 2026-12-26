module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part1
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part2
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part3
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part4
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part5
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part6
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part7
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part8
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part9
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part10
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part11
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType16Part12

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16List : localBlocks ⟨1, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (7,0), (7,1), (7,2), (7,3), (8,0), (8,1), (8,2), (9,0), (9,1), (10,0)] := by decide +kernel
theorem secondOpenT16 : typeCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT16List]
  simp only [List.all_cons, List.all_nil, secondOpenT16B0, secondOpenT16B1, secondOpenT16B2, secondOpenT16B3, secondOpenT16B4, secondOpenT16B5, secondOpenT16B6, secondOpenT16B7, secondOpenT16B8, secondOpenT16B9, secondOpenT16B10, secondOpenT16B11, secondOpenT16B12, secondOpenT16B13, secondOpenT16B14, secondOpenT16B15, secondOpenT16B16, secondOpenT16B17, secondOpenT16B18, secondOpenT16B19, secondOpenT16B20, secondOpenT16B21, secondOpenT16B22, secondOpenT16B23, secondOpenT16B24, secondOpenT16B25, secondOpenT16B26, secondOpenT16B27, secondOpenT16B28, secondOpenT16B29, secondOpenT16B30, secondOpenT16B31, secondOpenT16B32, secondOpenT16B33, secondOpenT16B34, secondOpenT16B35, secondOpenT16B36, secondOpenT16B37, secondOpenT16B38, secondOpenT16B39, secondOpenT16B40, secondOpenT16B41, secondOpenT16B42, secondOpenT16B43, secondOpenT16B44, secondOpenT16B45, secondOpenT16B46, secondOpenT16B47, secondOpenT16B48, secondOpenT16B49, secondOpenT16B50, secondOpenT16B51, secondOpenT16B52, secondOpenT16B53, secondOpenT16B54, secondOpenT16B55, secondOpenT16B56, secondOpenT16B57, secondOpenT16B58, secondOpenT16B59, secondOpenT16B60, secondOpenT16B61, secondOpenT16B62, secondOpenT16B63, secondOpenT16B64, secondOpenT16B65]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16

end Conjectures.Erdos.P931.JetThirdCore
