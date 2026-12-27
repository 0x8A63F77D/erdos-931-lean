module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B7S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B7S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B7S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B7S36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B7J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 12 thirdOpenT10B7S0 thirdOpenT10B7S12
theorem thirdOpenT10B7J36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 12 thirdOpenT10B7J24 thirdOpenT10B7S24
theorem thirdOpenT10B7J41 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 5 thirdOpenT10B7J36 thirdOpenT10B7S36
theorem thirdOpenT10B7 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 41 (by decide +kernel) thirdOpenT10B7J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B7
theorem thirdOpenT10B8S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B8S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B8J23 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 11 thirdOpenT10B8S0 thirdOpenT10B8S12
theorem thirdOpenT10B8 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 23 (by decide +kernel) thirdOpenT10B8J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B8
theorem thirdOpenT10B9S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B9 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 11 (by decide +kernel) thirdOpenT10B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B9
theorem thirdOpenT10B10S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B10 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 4 (by decide +kernel) thirdOpenT10B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B10
theorem thirdOpenT10B11S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B11 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 1 (by decide +kernel) thirdOpenT10B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B11

end Conjectures.Erdos.P931.JetThirdCore
