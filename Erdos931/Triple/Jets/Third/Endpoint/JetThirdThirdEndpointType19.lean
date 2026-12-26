module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointType19Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT19List : localBlocks ⟨1, 1, 1, 4⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem thirdEndpointT19 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT19List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT19B0, thirdEndpointT19B1, thirdEndpointT19B2, thirdEndpointT19B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT19

end Conjectures.Erdos.P931.JetThirdCore
