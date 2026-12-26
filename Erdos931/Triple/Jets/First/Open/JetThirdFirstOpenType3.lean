module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType3Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT3List : localBlocks ⟨0, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (1,0)] := by decide +kernel

theorem firstOpenT3 : typeCheck firstOpenCachedGroups ⟨0, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT3List]
  simp only [List.all_cons, List.all_nil, firstOpenT3B0, firstOpenT3B1, firstOpenT3B2, firstOpenT3B3]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT3
