module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part1
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part2
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part3
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part4
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part5
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part6
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part7
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part8
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part9
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part10
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part11
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType16Part12

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16List : localBlocks ⟨1, 1, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5), (4,6), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (7,0), (7,1), (7,2), (7,3), (8,0), (8,1), (8,2), (9,0), (9,1), (10,0)] := by decide +kernel
theorem fourthOpenT16 : typeCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT16List]
  simp only [List.all_cons, List.all_nil, fourthOpenT16B0, fourthOpenT16B1, fourthOpenT16B2, fourthOpenT16B3, fourthOpenT16B4, fourthOpenT16B5, fourthOpenT16B6, fourthOpenT16B7, fourthOpenT16B8, fourthOpenT16B9, fourthOpenT16B10, fourthOpenT16B11, fourthOpenT16B12, fourthOpenT16B13, fourthOpenT16B14, fourthOpenT16B15, fourthOpenT16B16, fourthOpenT16B17, fourthOpenT16B18, fourthOpenT16B19, fourthOpenT16B20, fourthOpenT16B21, fourthOpenT16B22, fourthOpenT16B23, fourthOpenT16B24, fourthOpenT16B25, fourthOpenT16B26, fourthOpenT16B27, fourthOpenT16B28, fourthOpenT16B29, fourthOpenT16B30, fourthOpenT16B31, fourthOpenT16B32, fourthOpenT16B33, fourthOpenT16B34, fourthOpenT16B35, fourthOpenT16B36, fourthOpenT16B37, fourthOpenT16B38, fourthOpenT16B39, fourthOpenT16B40, fourthOpenT16B41, fourthOpenT16B42, fourthOpenT16B43, fourthOpenT16B44, fourthOpenT16B45, fourthOpenT16B46, fourthOpenT16B47, fourthOpenT16B48, fourthOpenT16B49, fourthOpenT16B50, fourthOpenT16B51, fourthOpenT16B52, fourthOpenT16B53, fourthOpenT16B54, fourthOpenT16B55, fourthOpenT16B56, fourthOpenT16B57, fourthOpenT16B58, fourthOpenT16B59, fourthOpenT16B60, fourthOpenT16B61, fourthOpenT16B62, fourthOpenT16B63, fourthOpenT16B64, fourthOpenT16B65]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16

end Conjectures.Erdos.P931.JetThirdCore
