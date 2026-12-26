module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType23Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT23List : localBlocks ⟨1, 1, 2, 3⟩ = [(0,0)] := by decide +kernel
theorem firstEndpointT23 : typeCheck firstEndpointCachedGroups ⟨1, 1, 2, 3⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT23List]
  simp only [List.all_cons, List.all_nil, firstEndpointT23B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT23

end Conjectures.Erdos.P931.JetThirdCore
