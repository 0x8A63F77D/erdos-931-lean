module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType18Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT18List : localBlocks ⟨1, 1, 1, 3⟩ = [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0)] := by decide +kernel
theorem secondEndpointT18 : typeCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT18List]
  simp only [List.all_cons, List.all_nil, secondEndpointT18B0, secondEndpointT18B1, secondEndpointT18B2, secondEndpointT18B3, secondEndpointT18B4, secondEndpointT18B5, secondEndpointT18B6, secondEndpointT18B7, secondEndpointT18B8, secondEndpointT18B9, secondEndpointT18B10, secondEndpointT18B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18

end Conjectures.Erdos.P931.JetThirdCore
