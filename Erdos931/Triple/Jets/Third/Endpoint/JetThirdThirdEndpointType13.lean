module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType13Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT13List : localBlocks ⟨1, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)] := by decide +kernel
theorem thirdEndpointT13 : typeCheck thirdEndpointCachedGroups ⟨1, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT13List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT13B0, thirdEndpointT13B1, thirdEndpointT13B2, thirdEndpointT13B3, thirdEndpointT13B4, thirdEndpointT13B5, thirdEndpointT13B6, thirdEndpointT13B7, thirdEndpointT13B8, thirdEndpointT13B9]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT13

end Conjectures.Erdos.P931.JetThirdCore
