module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType12Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT12List : localBlocks ⟨1, 0, 1, 3⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem thirdEndpointT12 : typeCheck thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT12List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT12B0, thirdEndpointT12B1, thirdEndpointT12B2, thirdEndpointT12B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT12

end Conjectures.Erdos.P931.JetThirdCore
