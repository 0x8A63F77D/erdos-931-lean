module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType5Part0
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType5Part1

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT5List : localBlocks ⟨0, 1, 1, 2⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,0), (3,1), (4,0)] := by decide +kernel
theorem secondOpenT5 : typeCheck secondOpenCachedGroups ⟨0, 1, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondOpenT5List]
  simp only [List.all_cons, List.all_nil, secondOpenT5B0, secondOpenT5B1, secondOpenT5B2, secondOpenT5B3, secondOpenT5B4, secondOpenT5B5, secondOpenT5B6, secondOpenT5B7, secondOpenT5B8, secondOpenT5B9, secondOpenT5B10, secondOpenT5B11, secondOpenT5B12, secondOpenT5B13, secondOpenT5B14]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT5

end Conjectures.Erdos.P931.JetThirdCore
