module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType22Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT22List : localBlocks ⟨1, 1, 2, 2⟩ = [(0,0), (0,1), (1,0)] := by decide +kernel
theorem fourthOpenT22 : typeCheck fourthOpenCachedGroups ⟨1, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT22List]
  simp only [List.all_cons, List.all_nil, fourthOpenT22B0, fourthOpenT22B1, fourthOpenT22B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT22

end Conjectures.Erdos.P931.JetThirdCore
