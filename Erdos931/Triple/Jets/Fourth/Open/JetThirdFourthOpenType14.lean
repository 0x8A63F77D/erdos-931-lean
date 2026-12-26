module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType14Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT14List : localBlocks ⟨1, 0, 2, 2⟩ = [(0,0), (1,0)] := by decide +kernel
theorem fourthOpenT14 : typeCheck fourthOpenCachedGroups ⟨1, 0, 2, 2⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT14List]
  simp only [List.all_cons, List.all_nil, fourthOpenT14B0, fourthOpenT14B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT14

end Conjectures.Erdos.P931.JetThirdCore
