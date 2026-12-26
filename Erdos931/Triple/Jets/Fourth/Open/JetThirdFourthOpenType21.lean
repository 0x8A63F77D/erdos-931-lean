module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType21Part0
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenType21Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT21List : localBlocks ⟨1, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1)] := by decide +kernel
theorem fourthOpenT21 : typeCheck fourthOpenCachedGroups ⟨1, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [fourthOpenT21List]
  simp only [List.all_cons, List.all_nil, fourthOpenT21B0, fourthOpenT21B1, fourthOpenT21B2, fourthOpenT21B3, fourthOpenT21B4, fourthOpenT21B5, fourthOpenT21B6, fourthOpenT21B7, fourthOpenT21B8, fourthOpenT21B9, fourthOpenT21B10, fourthOpenT21B11, fourthOpenT21B12, fourthOpenT21B13, fourthOpenT21B14, fourthOpenT21B15, fourthOpenT21B16, fourthOpenT21B17, fourthOpenT21B18, fourthOpenT21B19]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT21

end Conjectures.Erdos.P931.JetThirdCore
