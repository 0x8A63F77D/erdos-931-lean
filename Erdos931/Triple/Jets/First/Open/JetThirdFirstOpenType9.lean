module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType9Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT9List : localBlocks ⟨0, 1, 2, 2⟩ = [(0,0), (0,1)] := by decide +kernel

theorem firstOpenT9 : typeCheck firstOpenCachedGroups ⟨0, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [firstOpenT9List]
  simp only [List.all_cons, List.all_nil, firstOpenT9B0, firstOpenT9B1]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT9
