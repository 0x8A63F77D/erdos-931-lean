module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointType15Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT15List : localBlocks ⟨1, 0, 3, 1⟩ = [(0,0)] := by decide +kernel
theorem secondEndpointT15 : typeCheck secondEndpointCachedGroups ⟨1, 0, 3, 1⟩ = true := by
  unfold typeCheck
  rw [secondEndpointT15List]
  simp only [List.all_cons, List.all_nil, secondEndpointT15B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT15

end Conjectures.Erdos.P931.JetThirdCore
