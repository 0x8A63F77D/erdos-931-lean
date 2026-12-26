module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType12Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT12List : localBlocks ⟨1, 0, 1, 3⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem secondEndpointT12 : typeCheck secondEndpointCachedGroups ⟨1, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT12List]
  simp only [List.all_cons, List.all_nil, secondEndpointT12B0, secondEndpointT12B1, secondEndpointT12B2, secondEndpointT12B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT12

end Conjectures.Erdos.P931.JetThirdCore
