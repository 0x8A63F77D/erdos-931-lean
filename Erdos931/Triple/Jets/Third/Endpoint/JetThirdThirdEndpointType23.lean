module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType23Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT23List : localBlocks ⟨1, 1, 2, 3⟩ = [(0,0)] := by decide +kernel
theorem thirdEndpointT23 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 2, 3⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT23List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT23B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT23

end Conjectures.Erdos.P931.JetThirdCore
