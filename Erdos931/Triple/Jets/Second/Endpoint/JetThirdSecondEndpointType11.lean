module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType11Part0
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType11Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT11List : localBlocks ⟨1, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0), (7,0)] := by decide +kernel
theorem secondEndpointT11 : typeCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT11List]
  simp only [List.all_cons, List.all_nil, secondEndpointT11B0, secondEndpointT11B1, secondEndpointT11B2, secondEndpointT11B3, secondEndpointT11B4, secondEndpointT11B5, secondEndpointT11B6, secondEndpointT11B7, secondEndpointT11B8, secondEndpointT11B9, secondEndpointT11B10, secondEndpointT11B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11

end Conjectures.Erdos.P931.JetThirdCore
