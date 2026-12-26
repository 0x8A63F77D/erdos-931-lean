module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType7Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT7List : localBlocks ⟨0, 1, 1, 4⟩ = [(0,0), (1,0)] := by decide +kernel
theorem thirdOpenT7 : typeCheck thirdOpenCachedGroups ⟨0, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT7List]
  simp only [List.all_cons, List.all_nil, thirdOpenT7B0, thirdOpenT7B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT7

end Conjectures.Erdos.P931.JetThirdCore
