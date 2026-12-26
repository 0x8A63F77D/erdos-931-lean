module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType5Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType5Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT5List : localBlocks ⟨0, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem firstEndpointT5 : typeCheck firstEndpointCachedGroups ⟨0, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT5List]
  simp only [List.all_cons, List.all_nil, firstEndpointT5B0, firstEndpointT5B1, firstEndpointT5B2, firstEndpointT5B3, firstEndpointT5B4, firstEndpointT5B5, firstEndpointT5B6, firstEndpointT5B7, firstEndpointT5B8, firstEndpointT5B9, firstEndpointT5B10, firstEndpointT5B11, firstEndpointT5B12, firstEndpointT5B13, firstEndpointT5B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT5

end Conjectures.Erdos.P931.JetThirdCore
