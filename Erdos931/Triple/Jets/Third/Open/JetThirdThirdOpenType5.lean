module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType5Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType5Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT5List : localBlocks ⟨0, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem thirdOpenT5 : typeCheck thirdOpenCachedGroups ⟨0, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT5List]
  simp only [List.all_cons, List.all_nil, thirdOpenT5B0, thirdOpenT5B1, thirdOpenT5B2, thirdOpenT5B3, thirdOpenT5B4, thirdOpenT5B5, thirdOpenT5B6, thirdOpenT5B7, thirdOpenT5B8, thirdOpenT5B9, thirdOpenT5B10, thirdOpenT5B11, thirdOpenT5B12, thirdOpenT5B13, thirdOpenT5B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT5

end Conjectures.Erdos.P931.JetThirdCore
