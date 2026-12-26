module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType23Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT23List : localBlocks ⟨1, 1, 2, 3⟩ = [(0,0)] := by decide +kernel

theorem firstOpenT23 : typeCheck firstOpenCachedGroups ⟨1, 1, 2, 3⟩ = true := by
  unfold typeCheck
  rw [firstOpenT23List]
  simp only [List.all_cons, List.all_nil, firstOpenT23B0]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT23
