module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType8Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT8List : localBlocks ⟨0, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1)] := by decide +kernel
theorem secondEndpointT8 : typeCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT8List]
  simp only [List.all_cons, List.all_nil, secondEndpointT8B0, secondEndpointT8B1, secondEndpointT8B2, secondEndpointT8B3, secondEndpointT8B4, secondEndpointT8B5, secondEndpointT8B6, secondEndpointT8B7]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8

end Conjectures.Erdos.P931.JetThirdCore
