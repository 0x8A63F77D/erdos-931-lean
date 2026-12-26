module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType1Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT1List : localBlocks ⟨0, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (3,0)] := by decide +kernel
theorem thirdEndpointT1 : typeCheck thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT1List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT1B0, thirdEndpointT1B1, thirdEndpointT1B2, thirdEndpointT1B3, thirdEndpointT1B4, thirdEndpointT1B5]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT1

end Conjectures.Erdos.P931.JetThirdCore
