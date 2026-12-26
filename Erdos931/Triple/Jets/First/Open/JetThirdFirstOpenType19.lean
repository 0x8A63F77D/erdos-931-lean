module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType19Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT19List : localBlocks ⟨1, 1, 1, 4⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel

theorem firstOpenT19 : typeCheck firstOpenCachedGroups ⟨1, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [firstOpenT19List]
  simp only [List.all_cons, List.all_nil, firstOpenT19B0, firstOpenT19B1, firstOpenT19B2, firstOpenT19B3]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT19
