module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType13Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT13List : localBlocks ⟨1, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)] := by decide +kernel
theorem secondEndpointT13 : typeCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT13List]
  simp only [List.all_cons, List.all_nil, secondEndpointT13B0, secondEndpointT13B1, secondEndpointT13B2, secondEndpointT13B3, secondEndpointT13B4, secondEndpointT13B5, secondEndpointT13B6, secondEndpointT13B7, secondEndpointT13B8, secondEndpointT13B9]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13

end Conjectures.Erdos.P931.JetThirdCore
