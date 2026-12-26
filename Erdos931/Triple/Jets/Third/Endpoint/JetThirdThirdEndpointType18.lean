module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType18Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT18List : localBlocks ⟨1, 1, 1, 3⟩ = [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0)] := by decide +kernel
theorem thirdEndpointT18 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT18List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT18B0, thirdEndpointT18B1, thirdEndpointT18B2, thirdEndpointT18B3, thirdEndpointT18B4, thirdEndpointT18B5, thirdEndpointT18B6, thirdEndpointT18B7, thirdEndpointT18B8, thirdEndpointT18B9, thirdEndpointT18B10, thirdEndpointT18B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT18

end Conjectures.Erdos.P931.JetThirdCore
