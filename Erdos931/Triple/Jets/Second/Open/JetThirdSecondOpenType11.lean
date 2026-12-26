module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType11Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType11Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT11List : localBlocks ⟨1, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0), (7,0)] := by decide +kernel
theorem secondOpenT11 : typeCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondOpenT11List]
  simp only [List.all_cons, List.all_nil, secondOpenT11B0, secondOpenT11B1, secondOpenT11B2, secondOpenT11B3, secondOpenT11B4, secondOpenT11B5, secondOpenT11B6, secondOpenT11B7, secondOpenT11B8, secondOpenT11B9, secondOpenT11B10, secondOpenT11B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11

end Conjectures.Erdos.P931.JetThirdCore
