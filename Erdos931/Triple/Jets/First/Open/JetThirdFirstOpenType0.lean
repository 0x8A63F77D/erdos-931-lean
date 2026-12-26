module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenBlockA
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType0Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType0Part1
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT0List : localBlocks ⟨0, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel

theorem firstOpenT0 : typeCheck firstOpenCachedGroups ⟨0, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT0List]
  simp only [List.all_cons, List.all_nil, firstBlockACheck, firstOpenT0B1, firstOpenT0B2, firstOpenT0B3, firstOpenT0B4, firstOpenT0B5, firstOpenT0B6, firstOpenT0B7, firstOpenT0B8, firstOpenT0B9, firstOpenT0B10, firstOpenT0B11, firstOpenT0B12, firstOpenT0B13, firstOpenT0B14]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT0
