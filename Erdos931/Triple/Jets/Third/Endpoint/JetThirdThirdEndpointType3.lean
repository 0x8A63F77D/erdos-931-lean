module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType3Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT3List : localBlocks ⟨0, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (1,0)] := by decide +kernel
theorem thirdEndpointT3 : typeCheck thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT3List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT3B0, thirdEndpointT3B1, thirdEndpointT3B2, thirdEndpointT3B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT3

end Conjectures.Erdos.P931.JetThirdCore
