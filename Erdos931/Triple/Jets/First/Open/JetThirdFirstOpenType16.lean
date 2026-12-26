module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part1
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part2
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part3
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part4
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part5
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part6
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part7
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part8
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part9
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part10
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part11
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType16Part12
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT16List : localBlocks ⟨1, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (7,0), (7,1), (7,2), (7,3), (8,0), (8,1), (8,2), (9,0), (9,1), (10,0)] := by decide +kernel

theorem firstOpenT16 : typeCheck firstOpenCachedGroups ⟨1, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT16List]
  simp only [List.all_cons, List.all_nil, firstOpenT16B0, firstOpenT16B1, firstOpenT16B2, firstOpenT16B3, firstOpenT16B4, firstOpenT16B5, firstOpenT16B6, firstOpenT16B7, firstOpenT16B8, firstOpenT16B9, firstOpenT16B10, firstOpenT16B11, firstOpenT16B12, firstOpenT16B13, firstOpenT16B14, firstOpenT16B15, firstOpenT16B16, firstOpenT16B17, firstOpenT16B18, firstOpenT16B19, firstOpenT16B20, firstOpenT16B21, firstOpenT16B22, firstOpenT16B23, firstOpenT16B24, firstOpenT16B25, firstOpenT16B26, firstOpenT16B27, firstOpenT16B28, firstOpenT16B29, firstOpenT16B30, firstOpenT16B31, firstOpenT16B32, firstOpenT16B33, firstOpenT16B34, firstOpenT16B35, firstOpenT16B36, firstOpenT16B37, firstOpenT16B38, firstOpenT16B39, firstOpenT16B40, firstOpenT16B41, firstOpenT16B42, firstOpenT16B43, firstOpenT16B44, firstOpenT16B45, firstOpenT16B46, firstOpenT16B47, firstOpenT16B48, firstOpenT16B49, firstOpenT16B50, firstOpenT16B51, firstOpenT16B52, firstOpenT16B53, firstOpenT16B54, firstOpenT16B55, firstOpenT16B56, firstOpenT16B57, firstOpenT16B58, firstOpenT16B59, firstOpenT16B60, firstOpenT16B61, firstOpenT16B62, firstOpenT16B63, firstOpenT16B64, firstOpenT16B65]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT16
