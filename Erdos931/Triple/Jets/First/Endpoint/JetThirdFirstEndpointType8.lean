module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType8Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT8List : localBlocks ⟨0, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1)] := by decide +kernel
theorem firstEndpointT8 : typeCheck firstEndpointCachedGroups ⟨0, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT8List]
  simp only [List.all_cons, List.all_nil, firstEndpointT8B0, firstEndpointT8B1, firstEndpointT8B2, firstEndpointT8B3, firstEndpointT8B4, firstEndpointT8B5, firstEndpointT8B6, firstEndpointT8B7]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT8

end Conjectures.Erdos.P931.JetThirdCore
