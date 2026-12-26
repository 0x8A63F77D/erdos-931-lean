module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType15Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT15List : localBlocks ⟨1, 0, 3, 1⟩ = [(0,0)] := by decide +kernel
theorem secondOpenT15 : typeCheck secondOpenCachedGroups ⟨1, 0, 3, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT15List]
  simp only [List.all_cons, List.all_nil, secondOpenT15B0]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT15

end Conjectures.Erdos.P931.JetThirdCore
