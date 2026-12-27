module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT19B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT19B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 0 0 7 (by decide +kernel) thirdOpenT19B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT19B0
theorem thirdOpenT19B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT19B1 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 1 0 4 (by decide +kernel) thirdOpenT19B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT19B1
theorem thirdOpenT19B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT19B2 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 2 0 2 (by decide +kernel) thirdOpenT19B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT19B2
theorem thirdOpenT19B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT19B3 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 4⟩ 3 0 1 (by decide +kernel) thirdOpenT19B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT19B3

end Conjectures.Erdos.P931.JetThirdCore
