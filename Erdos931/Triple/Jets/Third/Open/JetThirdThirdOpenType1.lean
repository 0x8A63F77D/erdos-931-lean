module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType1Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT1List : localBlocks ⟨0, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (3,0)] := by decide +kernel
theorem thirdOpenT1 : typeCheck thirdOpenCachedGroups ⟨0, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT1List]
  simp only [List.all_cons, List.all_nil, thirdOpenT1B0, thirdOpenT1B1, thirdOpenT1B2, thirdOpenT1B3, thirdOpenT1B4, thirdOpenT1B5]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT1

end Conjectures.Erdos.P931.JetThirdCore
