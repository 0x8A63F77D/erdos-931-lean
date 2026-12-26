module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType2Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT2List : localBlocks ⟨0, 0, 1, 3⟩ = [(0,0), (1,0)] := by decide +kernel

theorem firstOpenT2 : typeCheck firstOpenCachedGroups ⟨0, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstOpenT2List]
  simp only [List.all_cons, List.all_nil, firstOpenT2B0, firstOpenT2B1]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT2
