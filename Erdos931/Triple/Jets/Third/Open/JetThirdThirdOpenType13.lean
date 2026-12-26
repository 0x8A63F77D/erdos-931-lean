module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType13Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT13List : localBlocks ⟨1, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)] := by decide +kernel
theorem thirdOpenT13 : typeCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT13List]
  simp only [List.all_cons, List.all_nil, thirdOpenT13B0, thirdOpenT13B1, thirdOpenT13B2, thirdOpenT13B3, thirdOpenT13B4, thirdOpenT13B5, thirdOpenT13B6, thirdOpenT13B7, thirdOpenT13B8, thirdOpenT13B9]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13

end Conjectures.Erdos.P931.JetThirdCore
