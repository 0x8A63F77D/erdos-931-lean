module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType19Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT19List : localBlocks ⟨1, 1, 1, 4⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem secondOpenT19 : typeCheck secondOpenCachedGroups ⟨1, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [secondOpenT19List]
  simp only [List.all_cons, List.all_nil, secondOpenT19B0, secondOpenT19B1, secondOpenT19B2, secondOpenT19B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT19

end Conjectures.Erdos.P931.JetThirdCore
