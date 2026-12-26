module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType1Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT1List : localBlocks ⟨0, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (3,0)] := by decide +kernel
theorem secondEndpointT1 : typeCheck secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT1List]
  simp only [List.all_cons, List.all_nil, secondEndpointT1B0, secondEndpointT1B1, secondEndpointT1B2, secondEndpointT1B3, secondEndpointT1B4, secondEndpointT1B5]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT1

end Conjectures.Erdos.P931.JetThirdCore
