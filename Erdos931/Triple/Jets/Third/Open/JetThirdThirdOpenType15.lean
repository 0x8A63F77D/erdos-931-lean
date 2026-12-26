module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType15Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT15List : localBlocks ⟨1, 0, 3, 1⟩ = [(0,0)] := by decide +kernel
theorem thirdOpenT15 : typeCheck thirdOpenCachedGroups ⟨1, 0, 3, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT15List]
  simp only [List.all_cons, List.all_nil, thirdOpenT15B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT15

end Conjectures.Erdos.P931.JetThirdCore
