module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType23Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT23List : localBlocks ⟨1, 1, 2, 3⟩ = [(0,0)] := by decide +kernel
theorem thirdOpenT23 : typeCheck thirdOpenCachedGroups ⟨1, 1, 2, 3⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT23List]
  simp only [List.all_cons, List.all_nil, thirdOpenT23B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT23

end Conjectures.Erdos.P931.JetThirdCore
