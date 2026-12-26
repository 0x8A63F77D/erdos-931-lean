module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType14Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT14List : localBlocks ⟨1, 0, 2, 2⟩ = [(0,0), (1,0)] := by decide +kernel

theorem firstOpenT14 : typeCheck firstOpenCachedGroups ⟨1, 0, 2, 2⟩ = true := by
  unfold typeCheck
  rw [firstOpenT14List]
  simp only [List.all_cons, List.all_nil, firstOpenT14B0, firstOpenT14B1]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT14
