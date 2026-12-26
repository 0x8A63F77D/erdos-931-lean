module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType20Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT20List : localBlocks ⟨1, 1, 1, 5⟩ = [(0,0)] := by decide +kernel
theorem secondOpenT20 : typeCheck secondOpenCachedGroups ⟨1, 1, 1, 5⟩ = true := by
  unfold typeCheck
  rw [secondOpenT20List]
  simp only [List.all_cons, List.all_nil, secondOpenT20B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT20

end Conjectures.Erdos.P931.JetThirdCore
