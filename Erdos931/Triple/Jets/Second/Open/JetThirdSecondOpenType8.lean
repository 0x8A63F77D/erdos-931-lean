module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType8Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT8List : localBlocks ⟨0, 1, 2, 1⟩ = [(0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (1,0), (1,1)] := by decide +kernel
theorem secondOpenT8 : typeCheck secondOpenCachedGroups ⟨0, 1, 2, 1⟩ = true := by
  unfold typeCheck
  rw [secondOpenT8List]
  simp only [List.all_cons, List.all_nil, secondOpenT8B0, secondOpenT8B1, secondOpenT8B2, secondOpenT8B3, secondOpenT8B4, secondOpenT8B5, secondOpenT8B6, secondOpenT8B7]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT8

end Conjectures.Erdos.P931.JetThirdCore
