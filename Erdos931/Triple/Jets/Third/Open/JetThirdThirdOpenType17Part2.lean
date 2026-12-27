module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT17B5S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B5S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B5S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B5S36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B5J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 12 thirdOpenT17B5S0 thirdOpenT17B5S12
theorem thirdOpenT17B5J36 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 12 thirdOpenT17B5J24 thirdOpenT17B5S24
theorem thirdOpenT17B5J41 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 5 thirdOpenT17B5J36 thirdOpenT17B5S36
theorem thirdOpenT17B5 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 41 (by decide +kernel) thirdOpenT17B5J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B5
theorem thirdOpenT17B6S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B6S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B6J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 11 thirdOpenT17B6S0 thirdOpenT17B6S12
theorem thirdOpenT17B6 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 23 (by decide +kernel) thirdOpenT17B6J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B6
theorem thirdOpenT17B7S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B7 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 11 (by decide +kernel) thirdOpenT17B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B7
theorem thirdOpenT17B8S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B8 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 4 (by decide +kernel) thirdOpenT17B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B8
theorem thirdOpenT17B9S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B9 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 1 (by decide +kernel) thirdOpenT17B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B9

end Conjectures.Erdos.P931.JetThirdCore
