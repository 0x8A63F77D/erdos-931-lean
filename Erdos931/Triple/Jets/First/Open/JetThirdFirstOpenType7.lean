module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType7Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT7List : localBlocks ⟨0, 1, 1, 4⟩ = [(0,0), (1,0)] := by decide +kernel

theorem firstOpenT7 : typeCheck firstOpenCachedGroups ⟨0, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [firstOpenT7List]
  simp only [List.all_cons, List.all_nil, firstOpenT7B0, firstOpenT7B1]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT7
