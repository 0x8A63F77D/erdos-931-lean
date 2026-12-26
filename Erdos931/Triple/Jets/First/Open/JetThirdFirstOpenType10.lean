module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part1
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part2
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part3
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part4
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part5
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part6
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part7
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part8
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType10Part9
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10List : localBlocks ⟨1, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (5,0), (5,1), (5,2), (5,3), (6,0), (6,1), (6,2), (7,0), (7,1), (7,2), (8,0), (8,1), (9,0), (9,1), (10,0), (11,0)] := by decide +kernel

theorem firstOpenT10 : typeCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT10List]
  simp only [List.all_cons, List.all_nil, firstOpenT10B0, firstOpenT10B1, firstOpenT10B2, firstOpenT10B3, firstOpenT10B4, firstOpenT10B5, firstOpenT10B6, firstOpenT10B7, firstOpenT10B8, firstOpenT10B9, firstOpenT10B10, firstOpenT10B11, firstOpenT10B12, firstOpenT10B13, firstOpenT10B14, firstOpenT10B15, firstOpenT10B16, firstOpenT10B17, firstOpenT10B18, firstOpenT10B19, firstOpenT10B20, firstOpenT10B21, firstOpenT10B22, firstOpenT10B23, firstOpenT10B24, firstOpenT10B25, firstOpenT10B26, firstOpenT10B27, firstOpenT10B28, firstOpenT10B29, firstOpenT10B30, firstOpenT10B31, firstOpenT10B32, firstOpenT10B33, firstOpenT10B34, firstOpenT10B35, firstOpenT10B36, firstOpenT10B37, firstOpenT10B38, firstOpenT10B39, firstOpenT10B40, firstOpenT10B41]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10
