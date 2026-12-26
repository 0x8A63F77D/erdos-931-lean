module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType14Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT14List : localBlocks ⟨1, 0, 2, 2⟩ = [(0,0), (1,0)] := by decide +kernel
theorem thirdOpenT14 : typeCheck thirdOpenCachedGroups ⟨1, 0, 2, 2⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT14List]
  simp only [List.all_cons, List.all_nil, thirdOpenT14B0, thirdOpenT14B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT14

end Conjectures.Erdos.P931.JetThirdCore
