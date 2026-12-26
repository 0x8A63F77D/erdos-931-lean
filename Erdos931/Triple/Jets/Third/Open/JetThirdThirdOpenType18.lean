module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType18Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT18List : localBlocks ⟨1, 1, 1, 3⟩ = [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1), (3,0), (3,1), (4,0), (5,0), (6,0)] := by decide +kernel
theorem thirdOpenT18 : typeCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT18List]
  simp only [List.all_cons, List.all_nil, thirdOpenT18B0, thirdOpenT18B1, thirdOpenT18B2, thirdOpenT18B3, thirdOpenT18B4, thirdOpenT18B5, thirdOpenT18B6, thirdOpenT18B7, thirdOpenT18B8, thirdOpenT18B9, thirdOpenT18B10, thirdOpenT18B11]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18

end Conjectures.Erdos.P931.JetThirdCore
