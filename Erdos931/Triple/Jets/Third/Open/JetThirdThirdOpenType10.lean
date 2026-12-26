module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part1
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part2
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part3
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part4
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part5
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part6
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part7
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part8
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType10Part9

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10List : localBlocks ⟨1, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1), (5,2), (5,3), (6,0), (6,1), (6,2), (7,0), (7,1), (7,2), (8,0), (8,1), (9,0), (9,1), (10,0), (11,0)] := by decide +kernel
theorem thirdOpenT10 : typeCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT10List]
  simp only [List.all_cons, List.all_nil, thirdOpenT10B0, thirdOpenT10B1, thirdOpenT10B2, thirdOpenT10B3, thirdOpenT10B4, thirdOpenT10B5, thirdOpenT10B6, thirdOpenT10B7, thirdOpenT10B8, thirdOpenT10B9, thirdOpenT10B10, thirdOpenT10B11, thirdOpenT10B12, thirdOpenT10B13, thirdOpenT10B14, thirdOpenT10B15, thirdOpenT10B16, thirdOpenT10B17, thirdOpenT10B18, thirdOpenT10B19, thirdOpenT10B20, thirdOpenT10B21, thirdOpenT10B22, thirdOpenT10B23, thirdOpenT10B24, thirdOpenT10B25, thirdOpenT10B26, thirdOpenT10B27, thirdOpenT10B28, thirdOpenT10B29, thirdOpenT10B30, thirdOpenT10B31, thirdOpenT10B32, thirdOpenT10B33, thirdOpenT10B34, thirdOpenT10B35, thirdOpenT10B36, thirdOpenT10B37, thirdOpenT10B38, thirdOpenT10B39, thirdOpenT10B40, thirdOpenT10B41]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10

end Conjectures.Erdos.P931.JetThirdCore
