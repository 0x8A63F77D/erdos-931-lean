module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType13Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT13List : localBlocks ⟨1, 0, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)] := by decide +kernel
theorem secondOpenT13 : typeCheck secondOpenCachedGroups ⟨1, 0, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT13List]
  simp only [List.all_cons, List.all_nil, secondOpenT13B0, secondOpenT13B1, secondOpenT13B2, secondOpenT13B3, secondOpenT13B4, secondOpenT13B5, secondOpenT13B6, secondOpenT13B7, secondOpenT13B8, secondOpenT13B9]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT13

end Conjectures.Erdos.P931.JetThirdCore
