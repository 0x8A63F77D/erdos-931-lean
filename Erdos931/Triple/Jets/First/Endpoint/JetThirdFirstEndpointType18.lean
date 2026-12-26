module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType18Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT18List : localBlocks ⟨1, 1, 1, 3⟩ = [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0)] := by decide +kernel
theorem firstEndpointT18 : typeCheck firstEndpointCachedGroups ⟨1, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT18List]
  simp only [List.all_cons, List.all_nil, firstEndpointT18B0, firstEndpointT18B1, firstEndpointT18B2, firstEndpointT18B3, firstEndpointT18B4, firstEndpointT18B5, firstEndpointT18B6, firstEndpointT18B7, firstEndpointT18B8, firstEndpointT18B9, firstEndpointT18B10, firstEndpointT18B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT18

end Conjectures.Erdos.P931.JetThirdCore
