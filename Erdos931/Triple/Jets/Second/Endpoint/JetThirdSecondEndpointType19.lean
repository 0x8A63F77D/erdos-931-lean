module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType19Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT19List : localBlocks ⟨1, 1, 1, 4⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem secondEndpointT19 : typeCheck secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT19List]
  simp only [List.all_cons, List.all_nil, secondEndpointT19B0, secondEndpointT19B1, secondEndpointT19B2, secondEndpointT19B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT19

end Conjectures.Erdos.P931.JetThirdCore
