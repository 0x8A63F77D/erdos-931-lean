module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType24Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT24List : localBlocks ⟨1, 1, 3, 1⟩ = [(0,0), (0,1), (0,2)] := by decide +kernel
theorem fourthOpenT24 : typeCheck fourthOpenCachedGroups ⟨1, 1, 3, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT24List]
  simp only [List.all_cons, List.all_nil, fourthOpenT24B0, fourthOpenT24B1, fourthOpenT24B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT24

end Conjectures.Erdos.P931.JetThirdCore
