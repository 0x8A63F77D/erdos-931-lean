module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part1
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part2
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part3
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part4
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part5
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part6
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part7
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part8
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType10Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10List : localBlocks ⟨1, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1), (5,2), (5,3), (6,0), (6,1), (6,2), (7,0), (7,1), (7,2), (8,0), (8,1), (9,0), (9,1), (10,0), (11,0)] := by decide +kernel
theorem fourthOpenT10 : typeCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT10List]
  simp only [List.all_cons, List.all_nil, fourthOpenT10B0, fourthOpenT10B1, fourthOpenT10B2, fourthOpenT10B3, fourthOpenT10B4, fourthOpenT10B5, fourthOpenT10B6, fourthOpenT10B7, fourthOpenT10B8, fourthOpenT10B9, fourthOpenT10B10, fourthOpenT10B11, fourthOpenT10B12, fourthOpenT10B13, fourthOpenT10B14, fourthOpenT10B15, fourthOpenT10B16, fourthOpenT10B17, fourthOpenT10B18, fourthOpenT10B19, fourthOpenT10B20, fourthOpenT10B21, fourthOpenT10B22, fourthOpenT10B23, fourthOpenT10B24, fourthOpenT10B25, fourthOpenT10B26, fourthOpenT10B27, fourthOpenT10B28, fourthOpenT10B29, fourthOpenT10B30, fourthOpenT10B31, fourthOpenT10B32, fourthOpenT10B33, fourthOpenT10B34, fourthOpenT10B35, fourthOpenT10B36, fourthOpenT10B37, fourthOpenT10B38, fourthOpenT10B39, fourthOpenT10B40, fourthOpenT10B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10

end Conjectures.Erdos.P931.JetThirdCore
