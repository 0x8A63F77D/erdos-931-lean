module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType18Part0
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT18List : localBlocks ⟨1, 1, 1, 3⟩ = [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0)] := by decide +kernel

theorem firstOpenT18 : typeCheck firstOpenCachedGroups ⟨1, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstOpenT18List]
  simp only [List.all_cons, List.all_nil, firstOpenT18B0, firstOpenT18B1, firstOpenT18B2, firstOpenT18B3, firstOpenT18B4, firstOpenT18B5, firstOpenT18B6, firstOpenT18B7, firstOpenT18B8, firstOpenT18B9, firstOpenT18B10, firstOpenT18B11]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT18
