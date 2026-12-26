module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType7Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT7List : localBlocks ⟨0, 1, 1, 4⟩ = [(0,0), (1,0)] := by decide +kernel
theorem thirdEndpointT7 : typeCheck thirdEndpointCachedGroups ⟨0, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT7List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT7B0, thirdEndpointT7B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT7

end Conjectures.Erdos.P931.JetThirdCore
