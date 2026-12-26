module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType6Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT6List : localBlocks ⟨0, 1, 1, 3⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0)] := by decide +kernel

theorem firstOpenT6 : typeCheck firstOpenCachedGroups ⟨0, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstOpenT6List]
  simp only [List.all_cons, List.all_nil, firstOpenT6B0, firstOpenT6B1, firstOpenT6B2, firstOpenT6B3, firstOpenT6B4]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT6
