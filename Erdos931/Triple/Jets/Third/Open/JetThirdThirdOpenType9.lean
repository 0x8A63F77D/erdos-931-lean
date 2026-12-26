module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType9Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT9List : localBlocks ⟨0, 1, 2, 2⟩ = [(0,0), (0,1)] := by decide +kernel
theorem thirdOpenT9 : typeCheck thirdOpenCachedGroups ⟨0, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT9List]
  simp only [List.all_cons, List.all_nil, thirdOpenT9B0, thirdOpenT9B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT9

end Conjectures.Erdos.P931.JetThirdCore
