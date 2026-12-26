module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType1Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT1List : localBlocks ⟨0, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (3,0)] := by decide +kernel
theorem firstEndpointT1 : typeCheck firstEndpointCachedGroups ⟨0, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT1List]
  simp only [List.all_cons, List.all_nil, firstEndpointT1B0, firstEndpointT1B1, firstEndpointT1B2, firstEndpointT1B3, firstEndpointT1B4, firstEndpointT1B5]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT1

end Conjectures.Erdos.P931.JetThirdCore
