module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType5Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType5Part1
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT5List : localBlocks ⟨0, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel

theorem firstOpenT5 : typeCheck firstOpenCachedGroups ⟨0, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstOpenT5List]
  simp only [List.all_cons, List.all_nil, firstOpenT5B0, firstOpenT5B1, firstOpenT5B2, firstOpenT5B3, firstOpenT5B4, firstOpenT5B5, firstOpenT5B6, firstOpenT5B7, firstOpenT5B8, firstOpenT5B9, firstOpenT5B10, firstOpenT5B11, firstOpenT5B12, firstOpenT5B13, firstOpenT5B14]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT5
