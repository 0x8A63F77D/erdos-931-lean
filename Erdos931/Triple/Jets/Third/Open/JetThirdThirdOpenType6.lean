module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType6Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT6List : localBlocks ⟨0, 1, 1, 3⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0)] := by decide +kernel
theorem thirdOpenT6 : typeCheck thirdOpenCachedGroups ⟨0, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT6List]
  simp only [List.all_cons, List.all_nil, thirdOpenT6B0, thirdOpenT6B1, thirdOpenT6B2, thirdOpenT6B3, thirdOpenT6B4]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT6

end Conjectures.Erdos.P931.JetThirdCore
