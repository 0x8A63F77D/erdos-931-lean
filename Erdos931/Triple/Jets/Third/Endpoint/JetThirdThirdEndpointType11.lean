module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType11Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType11Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT11List : localBlocks ⟨1, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0), (7,0)] := by decide +kernel
theorem thirdEndpointT11 : typeCheck thirdEndpointCachedGroups ⟨1, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT11List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT11B0, thirdEndpointT11B1, thirdEndpointT11B2, thirdEndpointT11B3, thirdEndpointT11B4, thirdEndpointT11B5, thirdEndpointT11B6, thirdEndpointT11B7, thirdEndpointT11B8, thirdEndpointT11B9, thirdEndpointT11B10, thirdEndpointT11B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT11

end Conjectures.Erdos.P931.JetThirdCore
