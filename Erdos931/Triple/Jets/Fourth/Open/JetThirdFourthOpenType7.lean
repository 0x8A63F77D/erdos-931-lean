module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType7Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT7List : localBlocks ⟨0, 1, 1, 4⟩ = [(0,0), (1,0)] := by decide +kernel
theorem fourthOpenT7 : typeCheck fourthOpenCachedGroups ⟨0, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT7List]
  simp only [List.all_cons, List.all_nil, fourthOpenT7B0, fourthOpenT7B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT7

end Conjectures.Erdos.P931.JetThirdCore
