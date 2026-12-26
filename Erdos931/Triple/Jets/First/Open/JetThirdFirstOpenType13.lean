module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType13Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT13List : localBlocks ⟨1, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)] := by decide +kernel

theorem firstOpenT13 : typeCheck firstOpenCachedGroups ⟨1, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT13List]
  simp only [List.all_cons, List.all_nil, firstOpenT13B0, firstOpenT13B1, firstOpenT13B2, firstOpenT13B3, firstOpenT13B4, firstOpenT13B5, firstOpenT13B6, firstOpenT13B7, firstOpenT13B8, firstOpenT13B9]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT13
