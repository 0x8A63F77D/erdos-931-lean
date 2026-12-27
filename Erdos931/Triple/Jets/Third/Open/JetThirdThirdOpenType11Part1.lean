module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT11B6S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B6 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 11 (by decide +kernel) thirdOpenT11B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B6
theorem thirdOpenT11B7S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B7 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 1 (by decide +kernel) thirdOpenT11B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B7
theorem thirdOpenT11B8S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B8 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 7 (by decide +kernel) thirdOpenT11B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B8
theorem thirdOpenT11B9S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B9 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 4 (by decide +kernel) thirdOpenT11B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B9
theorem thirdOpenT11B10S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B10 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 2 (by decide +kernel) thirdOpenT11B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B10
theorem thirdOpenT11B11S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B11 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 1 (by decide +kernel) thirdOpenT11B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B11

end Conjectures.Erdos.P931.JetThirdCore
