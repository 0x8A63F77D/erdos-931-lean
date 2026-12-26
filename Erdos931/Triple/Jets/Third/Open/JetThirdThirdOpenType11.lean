module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType11Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType11Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT11List : localBlocks ⟨1, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0), (7,0)] := by decide +kernel
theorem thirdOpenT11 : typeCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT11List]
  simp only [List.all_cons, List.all_nil, thirdOpenT11B0, thirdOpenT11B1, thirdOpenT11B2, thirdOpenT11B3, thirdOpenT11B4, thirdOpenT11B5, thirdOpenT11B6, thirdOpenT11B7, thirdOpenT11B8, thirdOpenT11B9, thirdOpenT11B10, thirdOpenT11B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11

end Conjectures.Erdos.P931.JetThirdCore
