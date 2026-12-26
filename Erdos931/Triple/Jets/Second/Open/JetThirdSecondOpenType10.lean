module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part1
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part2
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part3
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part4
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part5
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part6
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part7
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part8
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType10Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT10List : localBlocks ⟨1, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1), (5,2), (5,3), (6,0), (6,1), (6,2), (7,0), (7,1), (7,2), (8,0), (8,1), (9,0), (9,1), (10,0), (11,0)] := by decide +kernel
theorem secondOpenT10 : typeCheck secondOpenCachedGroups ⟨1, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT10List]
  simp only [List.all_cons, List.all_nil, secondOpenT10B0, secondOpenT10B1, secondOpenT10B2, secondOpenT10B3, secondOpenT10B4, secondOpenT10B5, secondOpenT10B6, secondOpenT10B7, secondOpenT10B8, secondOpenT10B9, secondOpenT10B10, secondOpenT10B11, secondOpenT10B12, secondOpenT10B13, secondOpenT10B14, secondOpenT10B15, secondOpenT10B16, secondOpenT10B17, secondOpenT10B18, secondOpenT10B19, secondOpenT10B20, secondOpenT10B21, secondOpenT10B22, secondOpenT10B23, secondOpenT10B24, secondOpenT10B25, secondOpenT10B26, secondOpenT10B27, secondOpenT10B28, secondOpenT10B29, secondOpenT10B30, secondOpenT10B31, secondOpenT10B32, secondOpenT10B33, secondOpenT10B34, secondOpenT10B35, secondOpenT10B36, secondOpenT10B37, secondOpenT10B38, secondOpenT10B39, secondOpenT10B40, secondOpenT10B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT10

end Conjectures.Erdos.P931.JetThirdCore
