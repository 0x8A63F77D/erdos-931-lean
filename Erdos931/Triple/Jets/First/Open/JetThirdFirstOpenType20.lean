module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType20Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT20List : localBlocks ⟨1, 1, 1, 5⟩ = [(0,0)] := by decide +kernel

theorem firstOpenT20 : typeCheck firstOpenCachedGroups ⟨1, 1, 1, 5⟩ = true := by
  unfold typeCheck
  rw [firstOpenT20List]
  simp only [List.all_cons, List.all_nil, firstOpenT20B0]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT20
