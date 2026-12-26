module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType1Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT1List : localBlocks ⟨0, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (3,0)] := by decide +kernel
theorem fourthOpenT1 : typeCheck fourthOpenCachedGroups ⟨0, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT1List]
  simp only [List.all_cons, List.all_nil, fourthOpenT1B0, fourthOpenT1B1, fourthOpenT1B2, fourthOpenT1B3, fourthOpenT1B4, fourthOpenT1B5]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT1

end Conjectures.Erdos.P931.JetThirdCore
