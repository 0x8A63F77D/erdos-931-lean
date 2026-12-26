module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType18Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT18List : localBlocks ⟨1, 1, 1, 3⟩ = [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0)] := by decide +kernel
theorem fourthOpenT18 : typeCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT18List]
  simp only [List.all_cons, List.all_nil, fourthOpenT18B0, fourthOpenT18B1, fourthOpenT18B2, fourthOpenT18B3, fourthOpenT18B4, fourthOpenT18B5, fourthOpenT18B6, fourthOpenT18B7, fourthOpenT18B8, fourthOpenT18B9, fourthOpenT18B10, fourthOpenT18B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18

end Conjectures.Erdos.P931.JetThirdCore
