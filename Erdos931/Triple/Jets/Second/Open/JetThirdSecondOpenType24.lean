module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType24Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT24List : localBlocks ⟨1, 1, 3, 1⟩ = [(0,0), (0,1), (0,2)] := by decide +kernel
theorem secondOpenT24 : typeCheck secondOpenCachedGroups ⟨1, 1, 3, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT24List]
  simp only [List.all_cons, List.all_nil, secondOpenT24B0, secondOpenT24B1, secondOpenT24B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT24

end Conjectures.Erdos.P931.JetThirdCore
