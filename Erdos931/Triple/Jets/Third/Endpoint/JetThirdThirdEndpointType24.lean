module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType24Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT24List : localBlocks ⟨1, 1, 3, 1⟩ = [(0,0), (0,1), (0,2)] := by decide +kernel
theorem thirdEndpointT24 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT24List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT24B0, thirdEndpointT24B1, thirdEndpointT24B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT24

end Conjectures.Erdos.P931.JetThirdCore
