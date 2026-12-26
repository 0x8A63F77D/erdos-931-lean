module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType6Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT6List : localBlocks ⟨0, 1, 1, 3⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0)] := by decide +kernel
theorem thirdEndpointT6 : typeCheck thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT6List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT6B0, thirdEndpointT6B1, thirdEndpointT6B2, thirdEndpointT6B3, thirdEndpointT6B4]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT6

end Conjectures.Erdos.P931.JetThirdCore
