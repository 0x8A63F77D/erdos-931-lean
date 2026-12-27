module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B2S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B2S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B2S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B2S36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B2S48 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 48 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B2J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 12 thirdOpenT4B2S0 thirdOpenT4B2S12
theorem thirdOpenT4B2J36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 12 thirdOpenT4B2J24 thirdOpenT4B2S24
theorem thirdOpenT4B2J48 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 12 thirdOpenT4B2J36 thirdOpenT4B2S36
theorem thirdOpenT4B2J53 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 53 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 5 thirdOpenT4B2J48 thirdOpenT4B2S48
theorem thirdOpenT4B2 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 2 53 (by decide +kernel) thirdOpenT4B2J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B2

end Conjectures.Erdos.P931.JetThirdCore
