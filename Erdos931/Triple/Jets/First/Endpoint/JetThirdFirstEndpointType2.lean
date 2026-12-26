module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType2Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT2List : localBlocks ⟨0, 0, 1, 3⟩ = [(0,0), (1,0)] := by decide +kernel
theorem firstEndpointT2 : typeCheck firstEndpointCachedGroups ⟨0, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT2List]
  simp only [List.all_cons, List.all_nil, firstEndpointT2B0, firstEndpointT2B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT2

end Conjectures.Erdos.P931.JetThirdCore
