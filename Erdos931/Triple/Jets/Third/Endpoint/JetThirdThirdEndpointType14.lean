module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType14Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT14List : localBlocks ⟨1, 0, 2, 2⟩ = [(0,0), (1,0)] := by decide +kernel
theorem thirdEndpointT14 : typeCheck thirdEndpointCachedGroups ⟨1, 0, 2, 2⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT14List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT14B0, thirdEndpointT14B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT14

end Conjectures.Erdos.P931.JetThirdCore
