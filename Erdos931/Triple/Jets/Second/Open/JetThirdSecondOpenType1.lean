module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType1Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT1List : localBlocks ⟨0, 0, 1, 2⟩ = [(0,0), (0,1), (1,0), (1,1), (2,0), (3,0)] := by decide +kernel
theorem secondOpenT1 : typeCheck secondOpenCachedGroups ⟨0, 0, 1, 2⟩ = true := by
  unfold typeCheck
  rw [secondOpenT1List]
  simp only [List.all_cons, List.all_nil, secondOpenT1B0, secondOpenT1B1, secondOpenT1B2, secondOpenT1B3, secondOpenT1B4, secondOpenT1B5]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT1

end Conjectures.Erdos.P931.JetThirdCore
