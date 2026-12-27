module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B3S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B3S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B3S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B3S36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B3J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 12 thirdOpenT4B3S0 thirdOpenT4B3S12
theorem thirdOpenT4B3J36 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 12 thirdOpenT4B3J24 thirdOpenT4B3S24
theorem thirdOpenT4B3J41 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 5 thirdOpenT4B3J36 thirdOpenT4B3S36
theorem thirdOpenT4B3 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 3 41 (by decide +kernel) thirdOpenT4B3J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B3
theorem thirdOpenT4B4S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B4S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B4S24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B4J24 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 12 thirdOpenT4B4S0 thirdOpenT4B4S12
theorem thirdOpenT4B4J31 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 7 thirdOpenT4B4J24 thirdOpenT4B4S24
theorem thirdOpenT4B4 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 0 4 31 (by decide +kernel) thirdOpenT4B4J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B4

end Conjectures.Erdos.P931.JetThirdCore
