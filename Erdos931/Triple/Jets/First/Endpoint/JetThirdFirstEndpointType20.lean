module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType20Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT20List : localBlocks ⟨1, 1, 1, 5⟩ = [(0,0)] := by decide +kernel
theorem firstEndpointT20 : typeCheck firstEndpointCachedGroups ⟨1, 1, 1, 5⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT20List]
  simp only [List.all_cons, List.all_nil, firstEndpointT20B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT20

end Conjectures.Erdos.P931.JetThirdCore
