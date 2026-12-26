module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType22Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT22List : localBlocks ⟨1, 1, 2, 2⟩ = [(0,0), (0,1), (1,0)] := by decide +kernel

theorem firstOpenT22 : typeCheck firstOpenCachedGroups ⟨1, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [firstOpenT22List]
  simp only [List.all_cons, List.all_nil, firstOpenT22B0, firstOpenT22B1, firstOpenT22B2]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT22
