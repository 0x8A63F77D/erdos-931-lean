module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType22Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT22List : localBlocks ⟨1, 1, 2, 2⟩ = [(0,0), (0,1), (1,0)] := by decide +kernel
theorem thirdEndpointT22 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT22List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT22B0, thirdEndpointT22B1, thirdEndpointT22B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT22

end Conjectures.Erdos.P931.JetThirdCore
