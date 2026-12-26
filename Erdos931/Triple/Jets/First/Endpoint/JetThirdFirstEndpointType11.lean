module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType11Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType11Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT11List : localBlocks ⟨1, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0), (7,0)] := by decide +kernel
theorem firstEndpointT11 : typeCheck firstEndpointCachedGroups ⟨1, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT11List]
  simp only [List.all_cons, List.all_nil, firstEndpointT11B0, firstEndpointT11B1, firstEndpointT11B2, firstEndpointT11B3, firstEndpointT11B4, firstEndpointT11B5, firstEndpointT11B6, firstEndpointT11B7, firstEndpointT11B8, firstEndpointT11B9, firstEndpointT11B10, firstEndpointT11B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT11

end Conjectures.Erdos.P931.JetThirdCore
