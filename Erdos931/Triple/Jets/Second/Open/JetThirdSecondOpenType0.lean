module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType0Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType0Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT0List : localBlocks ⟨0, 0, 1, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem secondOpenT0 : typeCheck secondOpenCachedGroups ⟨0, 0, 1, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT0List]
  simp only [List.all_cons, List.all_nil, secondOpenT0B0, secondOpenT0B1, secondOpenT0B2, secondOpenT0B3, secondOpenT0B4, secondOpenT0B5, secondOpenT0B6, secondOpenT0B7, secondOpenT0B8, secondOpenT0B9, secondOpenT0B10, secondOpenT0B11, secondOpenT0B12, secondOpenT0B13, secondOpenT0B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT0

end Conjectures.Erdos.P931.JetThirdCore
