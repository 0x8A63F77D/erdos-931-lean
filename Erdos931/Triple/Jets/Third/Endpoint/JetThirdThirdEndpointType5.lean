module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType5Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType5Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT5List : localBlocks ⟨0, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem thirdEndpointT5 : typeCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT5List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT5B0, thirdEndpointT5B1, thirdEndpointT5B2, thirdEndpointT5B3, thirdEndpointT5B4, thirdEndpointT5B5, thirdEndpointT5B6, thirdEndpointT5B7, thirdEndpointT5B8, thirdEndpointT5B9, thirdEndpointT5B10, thirdEndpointT5B11, thirdEndpointT5B12, thirdEndpointT5B13, thirdEndpointT5B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5

end Conjectures.Erdos.P931.JetThirdCore
