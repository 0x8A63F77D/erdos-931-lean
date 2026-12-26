module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType12Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT12List : localBlocks ⟨1, 0, 1, 3⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem firstEndpointT12 : typeCheck firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT12List]
  simp only [List.all_cons, List.all_nil, firstEndpointT12B0, firstEndpointT12B1, firstEndpointT12B2, firstEndpointT12B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT12

end Conjectures.Erdos.P931.JetThirdCore
