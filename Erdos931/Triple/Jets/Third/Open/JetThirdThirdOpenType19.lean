module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType19Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT19List : localBlocks ⟨1, 1, 1, 4⟩ = [(0,0), (1,0), (2,0), (3,0)] := by decide +kernel
theorem thirdOpenT19 : typeCheck thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT19List]
  simp only [List.all_cons, List.all_nil, thirdOpenT19B0, thirdOpenT19B1, thirdOpenT19B2, thirdOpenT19B3]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT19

end Conjectures.Erdos.P931.JetThirdCore
