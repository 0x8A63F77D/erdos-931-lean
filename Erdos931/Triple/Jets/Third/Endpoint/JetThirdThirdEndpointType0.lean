module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType0Part0
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType0Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT0List : localBlocks ⟨0, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem thirdEndpointT0 : typeCheck thirdEndpointCachedGroups ⟨0, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT0List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT0B0, thirdEndpointT0B1, thirdEndpointT0B2, thirdEndpointT0B3, thirdEndpointT0B4, thirdEndpointT0B5, thirdEndpointT0B6, thirdEndpointT0B7, thirdEndpointT0B8, thirdEndpointT0B9, thirdEndpointT0B10, thirdEndpointT0B11, thirdEndpointT0B12, thirdEndpointT0B13, thirdEndpointT0B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT0

end Conjectures.Erdos.P931.JetThirdCore
