module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType8Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT8List : localBlocks ⟨0, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1)] := by decide +kernel
theorem thirdOpenT8 : typeCheck thirdOpenCachedGroups ⟨0, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT8List]
  simp only [List.all_cons, List.all_nil, thirdOpenT8B0, thirdOpenT8B1, thirdOpenT8B2, thirdOpenT8B3, thirdOpenT8B4, thirdOpenT8B5, thirdOpenT8B6, thirdOpenT8B7]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT8

end Conjectures.Erdos.P931.JetThirdCore
