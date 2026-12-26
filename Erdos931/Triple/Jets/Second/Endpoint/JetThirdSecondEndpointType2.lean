module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType2Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT2List : localBlocks ⟨0, 0, 1, 3⟩ = [(0,0), (1,0)] := by decide +kernel
theorem secondEndpointT2 : typeCheck secondEndpointCachedGroups ⟨0, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT2List]
  simp only [List.all_cons, List.all_nil, secondEndpointT2B0, secondEndpointT2B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT2

end Conjectures.Erdos.P931.JetThirdCore
