module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType8Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT8List : localBlocks ⟨0, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1)] := by decide +kernel
theorem fourthOpenT8 : typeCheck fourthOpenCachedGroups ⟨0, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT8List]
  simp only [List.all_cons, List.all_nil, fourthOpenT8B0, fourthOpenT8B1, fourthOpenT8B2, fourthOpenT8B3, fourthOpenT8B4, fourthOpenT8B5, fourthOpenT8B6, fourthOpenT8B7]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT8

end Conjectures.Erdos.P931.JetThirdCore
