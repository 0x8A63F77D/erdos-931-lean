module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType14Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT14List : localBlocks ⟨1, 0, 2, 2⟩ = [(0,0), (1,0)] := by decide +kernel
theorem firstEndpointT14 : typeCheck firstEndpointCachedGroups ⟨1, 0, 2, 2⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT14List]
  simp only [List.all_cons, List.all_nil, firstEndpointT14B0, firstEndpointT14B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT14

end Conjectures.Erdos.P931.JetThirdCore
