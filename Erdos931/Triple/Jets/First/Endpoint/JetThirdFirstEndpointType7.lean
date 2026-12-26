module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType7Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT7List : localBlocks ⟨0, 1, 1, 4⟩ = [(0,0), (1,0)] := by decide +kernel
theorem firstEndpointT7 : typeCheck firstEndpointCachedGroups ⟨0, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT7List]
  simp only [List.all_cons, List.all_nil, firstEndpointT7B0, firstEndpointT7B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT7

end Conjectures.Erdos.P931.JetThirdCore
