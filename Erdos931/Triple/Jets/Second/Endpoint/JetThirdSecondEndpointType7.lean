module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType7Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT7List : localBlocks ⟨0, 1, 1, 4⟩ = [(0,0), (1,0)] := by decide +kernel
theorem secondEndpointT7 : typeCheck secondEndpointCachedGroups ⟨0, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT7List]
  simp only [List.all_cons, List.all_nil, secondEndpointT7B0, secondEndpointT7B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT7

end Conjectures.Erdos.P931.JetThirdCore
