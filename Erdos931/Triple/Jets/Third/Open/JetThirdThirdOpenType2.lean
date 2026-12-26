module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType2Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT2List : localBlocks ⟨0, 0, 1, 3⟩ = [(0,0), (1,0)] := by decide +kernel
theorem thirdOpenT2 : typeCheck thirdOpenCachedGroups ⟨0, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT2List]
  simp only [List.all_cons, List.all_nil, thirdOpenT2B0, thirdOpenT2B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT2

end Conjectures.Erdos.P931.JetThirdCore
