module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType20Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT20List : localBlocks ⟨1, 1, 1, 5⟩ = [(0,0)] := by decide +kernel
theorem secondEndpointT20 : typeCheck secondEndpointCachedGroups ⟨1, 1, 1, 5⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT20List]
  simp only [List.all_cons, List.all_nil, secondEndpointT20B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT20

end Conjectures.Erdos.P931.JetThirdCore
