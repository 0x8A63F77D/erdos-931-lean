module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType2Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT2List : localBlocks ⟨0, 0, 1, 3⟩ = [(0,0), (1,0)] := by decide +kernel
theorem thirdEndpointT2 : typeCheck thirdEndpointCachedGroups ⟨0, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT2List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT2B0, thirdEndpointT2B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT2

end Conjectures.Erdos.P931.JetThirdCore
