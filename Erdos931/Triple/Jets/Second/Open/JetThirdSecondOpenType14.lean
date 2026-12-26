module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType14Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT14List : localBlocks ⟨1, 0, 2, 2⟩ = [(0,0), (1,0)] := by decide +kernel
theorem secondOpenT14 : typeCheck secondOpenCachedGroups ⟨1, 0, 2, 2⟩ = true := by
  unfold typeCheck
  rw [secondOpenT14List]
  simp only [List.all_cons, List.all_nil, secondOpenT14B0, secondOpenT14B1]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT14

end Conjectures.Erdos.P931.JetThirdCore
