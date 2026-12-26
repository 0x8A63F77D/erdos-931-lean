module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType0Part0
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointType0Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT0List : localBlocks ⟨0, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem firstEndpointT0 : typeCheck firstEndpointCachedGroups ⟨0, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [firstEndpointT0List]
  simp only [List.all_cons, List.all_nil, firstEndpointT0B0, firstEndpointT0B1, firstEndpointT0B2, firstEndpointT0B3, firstEndpointT0B4, firstEndpointT0B5, firstEndpointT0B6, firstEndpointT0B7, firstEndpointT0B8, firstEndpointT0B9, firstEndpointT0B10, firstEndpointT0B11, firstEndpointT0B12, firstEndpointT0B13, firstEndpointT0B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT0

end Conjectures.Erdos.P931.JetThirdCore
