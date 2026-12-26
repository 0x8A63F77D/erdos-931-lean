module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType14Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT14List : localBlocks ⟨1, 0, 2, 2⟩ = [(0,0), (1,0)] := by decide +kernel
theorem secondEndpointT14 : typeCheck secondEndpointCachedGroups ⟨1, 0, 2, 2⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT14List]
  simp only [List.all_cons, List.all_nil, secondEndpointT14B0, secondEndpointT14B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT14

end Conjectures.Erdos.P931.JetThirdCore
