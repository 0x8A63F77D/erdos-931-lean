module
public import Conjectures.Erdos.P931.JetThirdThirdEndpointType20Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT20List : localBlocks ⟨1, 1, 1, 5⟩ = [(0,0)] := by decide +kernel
theorem thirdEndpointT20 : typeCheck thirdEndpointCachedGroups ⟨1, 1, 1, 5⟩ = true := by
  unfold typeCheck
  rw [thirdEndpointT20List]
  simp only [List.all_cons, List.all_nil, thirdEndpointT20B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT20

end Conjectures.Erdos.P931.JetThirdCore
