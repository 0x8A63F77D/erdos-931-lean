module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType12Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT12List : localBlocks ⟨1, 0, 1, 3⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel

theorem firstOpenT12 : typeCheck firstOpenCachedGroups ⟨1, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstOpenT12List]
  simp only [List.all_cons, List.all_nil, firstOpenT12B0, firstOpenT12B1, firstOpenT12B2, firstOpenT12B3]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT12
