module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenType24Part0

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT24List : localBlocks ⟨1, 1, 3, 1⟩ = [(0,0), (0,1), (0,2)] := by decide +kernel
theorem thirdOpenT24 : typeCheck thirdOpenCachedGroups ⟨1, 1, 3, 1⟩ = true := by
  unfold typeCheck
  rw [thirdOpenT24List]
  simp only [List.all_cons, List.all_nil, thirdOpenT24B0, thirdOpenT24B1, thirdOpenT24B2]
  rfl
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT24

end Conjectures.Erdos.P931.JetThirdCore
