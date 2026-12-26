module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType3Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT3List : localBlocks ⟨0, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (1,0)] := by decide +kernel
theorem thirdOpenT3 : typeCheck thirdOpenCachedGroups ⟨0, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT3List]
  simp only [List.all_cons, List.all_nil, thirdOpenT3B0, thirdOpenT3B1, thirdOpenT3B2, thirdOpenT3B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT3

end Conjectures.Erdos.P931.JetThirdCore
