module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType21Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType21Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT21List : localBlocks ⟨1, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1)] := by decide +kernel
theorem secondOpenT21 : typeCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT21List]
  simp only [List.all_cons, List.all_nil, secondOpenT21B0, secondOpenT21B1, secondOpenT21B2, secondOpenT21B3, secondOpenT21B4, secondOpenT21B5, secondOpenT21B6, secondOpenT21B7, secondOpenT21B8, secondOpenT21B9, secondOpenT21B10, secondOpenT21B11, secondOpenT21B12, secondOpenT21B13, secondOpenT21B14, secondOpenT21B15, secondOpenT21B16, secondOpenT21B17, secondOpenT21B18, secondOpenT21B19]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21

end Conjectures.Erdos.P931.JetThirdCore
