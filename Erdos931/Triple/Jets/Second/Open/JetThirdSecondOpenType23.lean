module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType23Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT23List : localBlocks ⟨1, 1, 2, 3⟩ = [(0,0)] := by decide +kernel
theorem secondOpenT23 : typeCheck secondOpenCachedGroups ⟨1, 1, 2, 3⟩ = true := by
  unfold typeCheck
  rw [secondOpenT23List]
  simp only [List.all_cons, List.all_nil, secondOpenT23B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT23

end Conjectures.Erdos.P931.JetThirdCore
