module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType0Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType0Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT0List : localBlocks ⟨0, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem thirdOpenT0 : typeCheck thirdOpenCachedGroups ⟨0, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT0List]
  simp only [List.all_cons, List.all_nil, thirdOpenT0B0, thirdOpenT0B1, thirdOpenT0B2, thirdOpenT0B3, thirdOpenT0B4, thirdOpenT0B5, thirdOpenT0B6, thirdOpenT0B7, thirdOpenT0B8, thirdOpenT0B9, thirdOpenT0B10, thirdOpenT0B11, thirdOpenT0B12, thirdOpenT0B13, thirdOpenT0B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT0

end Conjectures.Erdos.P931.JetThirdCore
