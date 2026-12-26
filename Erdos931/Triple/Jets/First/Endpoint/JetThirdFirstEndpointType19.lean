module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType19Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT19List : localBlocks ⟨1, 1, 1, 4⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem firstEndpointT19 : typeCheck firstEndpointCachedGroups ⟨1, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT19List]
  simp only [List.all_cons, List.all_nil, firstEndpointT19B0, firstEndpointT19B1, firstEndpointT19B2, firstEndpointT19B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT19

end Conjectures.Erdos.P931.JetThirdCore
