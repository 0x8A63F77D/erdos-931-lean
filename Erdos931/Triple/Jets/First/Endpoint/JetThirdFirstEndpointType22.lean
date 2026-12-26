module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType22Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT22List : localBlocks ⟨1, 1, 2, 2⟩ = [(0,0), (0,1), (1,0)] := by decide +kernel
theorem firstEndpointT22 : typeCheck firstEndpointCachedGroups ⟨1, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT22List]
  simp only [List.all_cons, List.all_nil, firstEndpointT22B0, firstEndpointT22B1, firstEndpointT22B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT22

end Conjectures.Erdos.P931.JetThirdCore
