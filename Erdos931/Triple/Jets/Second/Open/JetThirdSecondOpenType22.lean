module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType22Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT22List : localBlocks ⟨1, 1, 2, 2⟩ = [(0,0), (0,1), (1,0)] := by decide +kernel
theorem secondOpenT22 : typeCheck secondOpenCachedGroups ⟨1, 1, 2, 2⟩ = true := by
  unfold typeCheck
  rw [secondOpenT22List]
  simp only [List.all_cons, List.all_nil, secondOpenT22B0, secondOpenT22B1, secondOpenT22B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT22

end Conjectures.Erdos.P931.JetThirdCore
