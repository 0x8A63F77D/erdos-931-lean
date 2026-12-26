module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType15Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT15List : localBlocks ⟨1, 0, 3, 1⟩ = [(0,0)] := by decide +kernel

theorem firstOpenT15 : typeCheck firstOpenCachedGroups ⟨1, 0, 3, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT15List]
  simp only [List.all_cons, List.all_nil, firstOpenT15B0]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT15
