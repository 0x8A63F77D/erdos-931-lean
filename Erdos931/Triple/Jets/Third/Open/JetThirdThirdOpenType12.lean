module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType12Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT12List : localBlocks ⟨1, 0, 1, 3⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem thirdOpenT12 : typeCheck thirdOpenCachedGroups ⟨1, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT12List]
  simp only [List.all_cons, List.all_nil, thirdOpenT12B0, thirdOpenT12B1, thirdOpenT12B2, thirdOpenT12B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT12

end Conjectures.Erdos.P931.JetThirdCore
