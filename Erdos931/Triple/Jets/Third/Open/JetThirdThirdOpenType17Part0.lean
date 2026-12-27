module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT17B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B0S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B0S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B0S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B0S48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 48 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B0J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 12 thirdOpenT17B0S0 thirdOpenT17B0S12
theorem thirdOpenT17B0J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 12 thirdOpenT17B0J24 thirdOpenT17B0S24
theorem thirdOpenT17B0J48 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 12 thirdOpenT17B0J36 thirdOpenT17B0S36
theorem thirdOpenT17B0J53 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 53 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 5 thirdOpenT17B0J48 thirdOpenT17B0S48
theorem thirdOpenT17B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 0 53 (by decide +kernel) thirdOpenT17B0J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B0

end Conjectures.Erdos.P931.JetThirdCore
