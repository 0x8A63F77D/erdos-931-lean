module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType8Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT8List : localBlocks ⟨0, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1)] := by decide +kernel
theorem thirdEndpointT8 : typeCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT8List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT8B0, thirdEndpointT8B1, thirdEndpointT8B2, thirdEndpointT8B3, thirdEndpointT8B4, thirdEndpointT8B5, thirdEndpointT8B6, thirdEndpointT8B7]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8

end Conjectures.Erdos.P931.JetThirdCore
