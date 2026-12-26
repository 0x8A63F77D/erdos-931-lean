module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType21Part0
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType21Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT21List : localBlocks ⟨1, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1)] := by decide +kernel
theorem thirdOpenT21 : typeCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT21List]
  simp only [List.all_cons, List.all_nil, thirdOpenT21B0, thirdOpenT21B1, thirdOpenT21B2, thirdOpenT21B3, thirdOpenT21B4, thirdOpenT21B5, thirdOpenT21B6, thirdOpenT21B7, thirdOpenT21B8, thirdOpenT21B9, thirdOpenT21B10, thirdOpenT21B11, thirdOpenT21B12, thirdOpenT21B13, thirdOpenT21B14, thirdOpenT21B15, thirdOpenT21B16, thirdOpenT21B17, thirdOpenT21B18, thirdOpenT21B19]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21

end Conjectures.Erdos.P931.JetThirdCore
