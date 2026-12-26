module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType13Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT13List : localBlocks ⟨1, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)] := by decide +kernel
theorem firstEndpointT13 : typeCheck firstEndpointCachedGroups ⟨1, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT13List]
  simp only [List.all_cons, List.all_nil, firstEndpointT13B0, firstEndpointT13B1, firstEndpointT13B2, firstEndpointT13B3, firstEndpointT13B4, firstEndpointT13B5, firstEndpointT13B6, firstEndpointT13B7, firstEndpointT13B8, firstEndpointT13B9]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT13

end Conjectures.Erdos.P931.JetThirdCore
