module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType15Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT15List : localBlocks ⟨1, 0, 3, 1⟩ = [(0,0)] := by decide +kernel
theorem firstEndpointT15 : typeCheck firstEndpointCachedGroups ⟨1, 0, 3, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT15List]
  simp only [List.all_cons, List.all_nil, firstEndpointT15B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT15

end Conjectures.Erdos.P931.JetThirdCore
