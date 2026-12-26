module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType1Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT1List : localBlocks ⟨0, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (3,0)] := by decide +kernel

theorem firstOpenT1 : typeCheck firstOpenCachedGroups ⟨0, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstOpenT1List]
  simp only [List.all_cons, List.all_nil, firstOpenT1B0, firstOpenT1B1, firstOpenT1B2, firstOpenT1B3, firstOpenT1B4, firstOpenT1B5]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT1
