module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType22Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT22List : localBlocks ⟨1, 1, 2, 2⟩ = [(0,0), (0,1), (1,0)] := by decide +kernel
theorem secondEndpointT22 : typeCheck secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT22List]
  simp only [List.all_cons, List.all_nil, secondEndpointT22B0, secondEndpointT22B1, secondEndpointT22B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT22

end Conjectures.Erdos.P931.JetThirdCore
