module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType11Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType11Part1
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT11List : localBlocks ⟨1, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0), (7,0)] := by decide +kernel

theorem firstOpenT11 : typeCheck firstOpenCachedGroups ⟨1, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstOpenT11List]
  simp only [List.all_cons, List.all_nil, firstOpenT11B0, firstOpenT11B1, firstOpenT11B2, firstOpenT11B3, firstOpenT11B4, firstOpenT11B5, firstOpenT11B6, firstOpenT11B7, firstOpenT11B8, firstOpenT11B9, firstOpenT11B10, firstOpenT11B11]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT11
