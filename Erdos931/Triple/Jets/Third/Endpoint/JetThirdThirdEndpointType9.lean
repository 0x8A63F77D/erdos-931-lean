module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType9Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT9List : localBlocks ⟨0, 1, 2, 2⟩ = [(0,0), (0,1)] := by decide +kernel
theorem thirdEndpointT9 : typeCheck thirdEndpointCachedGroups ⟨0, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT9List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT9B0, thirdEndpointT9B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT9

end Conjectures.Erdos.P931.JetThirdCore
