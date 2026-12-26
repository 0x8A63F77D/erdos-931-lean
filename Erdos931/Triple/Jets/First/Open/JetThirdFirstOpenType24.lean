module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType24Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT24List : localBlocks ⟨1, 1, 3, 1⟩ = [(0,0), (0,1), (0,2)] := by decide +kernel

theorem firstOpenT24 : typeCheck firstOpenCachedGroups ⟨1, 1, 3, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT24List]
  simp only [List.all_cons, List.all_nil, firstOpenT24B0, firstOpenT24B1, firstOpenT24B2]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT24
