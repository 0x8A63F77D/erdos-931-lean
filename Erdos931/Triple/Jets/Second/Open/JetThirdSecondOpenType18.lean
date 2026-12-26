module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenType18Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT18List : localBlocks ⟨1, 1, 1, 3⟩ = [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0)] := by decide +kernel
theorem secondOpenT18 : typeCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [secondOpenT18List]
  simp only [List.all_cons, List.all_nil, secondOpenT18B0, secondOpenT18B1, secondOpenT18B2, secondOpenT18B3, secondOpenT18B4, secondOpenT18B5, secondOpenT18B6, secondOpenT18B7, secondOpenT18B8, secondOpenT18B9, secondOpenT18B10, secondOpenT18B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18

end Conjectures.Erdos.P931.JetThirdCore
