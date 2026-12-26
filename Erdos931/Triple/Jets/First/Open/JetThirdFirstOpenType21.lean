module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType21Part0
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenType21Part1
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT21List : localBlocks ⟨1, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (2,0), (2,1), (2,2), (2,3), (3,0), (3,1)] := by decide +kernel

theorem firstOpenT21 : typeCheck firstOpenCachedGroups ⟨1, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [firstOpenT21List]
  simp only [List.all_cons, List.all_nil, firstOpenT21B0, firstOpenT21B1, firstOpenT21B2, firstOpenT21B3, firstOpenT21B4, firstOpenT21B5, firstOpenT21B6, firstOpenT21B7, firstOpenT21B8, firstOpenT21B9, firstOpenT21B10, firstOpenT21B11, firstOpenT21B12, firstOpenT21B13, firstOpenT21B14, firstOpenT21B15, firstOpenT21B16, firstOpenT21B17, firstOpenT21B18, firstOpenT21B19]
  rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT21
