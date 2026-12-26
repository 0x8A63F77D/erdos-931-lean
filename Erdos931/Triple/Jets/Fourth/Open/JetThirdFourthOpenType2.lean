module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType2Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT2List : localBlocks ⟨0, 0, 1, 3⟩ = [(0,0), (1,0)] := by decide +kernel
theorem fourthOpenT2 : typeCheck fourthOpenCachedGroups ⟨0, 0, 1, 3⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT2List]
  simp only [List.all_cons, List.all_nil, fourthOpenT2B0, fourthOpenT2B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT2

end Conjectures.Erdos.P931.JetThirdCore
