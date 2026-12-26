module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType23Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT23List : localBlocks ⟨1, 1, 2, 3⟩ = [(0,0)] := by decide +kernel
theorem secondEndpointT23 : typeCheck secondEndpointCachedGroups ⟨1, 1, 2, 3⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT23List]
  simp only [List.all_cons, List.all_nil, secondEndpointT23B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT23

end Conjectures.Erdos.P931.JetThirdCore
