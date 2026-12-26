module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType8Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT8List : localBlocks ⟨0, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1)] := by decide +kernel

theorem firstOpenT8 : typeCheck firstOpenCachedGroups ⟨0, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT8List]
  simp only [List.all_cons, List.all_nil, firstOpenT8B0, firstOpenT8B1, firstOpenT8B2, firstOpenT8B3, firstOpenT8B4, firstOpenT8B5, firstOpenT8B6, firstOpenT8B7]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT8
