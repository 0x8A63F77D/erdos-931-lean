module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType22Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT22List : localBlocks ⟨1, 1, 2, 2⟩ = [(0,0), (0,1), (1,0)] := by decide +kernel
theorem thirdOpenT22 : typeCheck thirdOpenCachedGroups ⟨1, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT22List]
  simp only [List.all_cons, List.all_nil, thirdOpenT22B0, thirdOpenT22B1, thirdOpenT22B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT22

end Conjectures.Erdos.P931.JetThirdCore
