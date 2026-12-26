module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType15Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT15List : localBlocks ⟨1, 0, 3, 1⟩ = [(0,0)] := by decide +kernel
theorem thirdEndpointT15 : typeCheck thirdEndpointCachedGroups ⟨1, 0, 3, 1⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT15List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT15B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT15

end Conjectures.Erdos.P931.JetThirdCore
