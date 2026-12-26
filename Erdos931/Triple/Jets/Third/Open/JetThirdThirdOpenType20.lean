module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType20Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT20List : localBlocks ⟨1, 1, 1, 5⟩ = [(0,0)] := by decide +kernel
theorem thirdOpenT20 : typeCheck thirdOpenCachedGroups ⟨1, 1, 1, 5⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT20List]
  simp only [List.all_cons, List.all_nil, thirdOpenT20B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT20

end Conjectures.Erdos.P931.JetThirdCore
