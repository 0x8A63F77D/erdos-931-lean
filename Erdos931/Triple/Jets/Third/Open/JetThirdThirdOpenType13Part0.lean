module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT13B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B0S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B0J23 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 11 thirdOpenT13B0S0 thirdOpenT13B0S12
theorem thirdOpenT13B0 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 0 23 (by decide +kernel) thirdOpenT13B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B0
theorem thirdOpenT13B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B1 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 1 11 (by decide +kernel) thirdOpenT13B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B1
theorem thirdOpenT13B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B2 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 2 4 (by decide +kernel) thirdOpenT13B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B2
theorem thirdOpenT13B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B3 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 0 3 1 (by decide +kernel) thirdOpenT13B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B3
theorem thirdOpenT13B4S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B4 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 0 11 (by decide +kernel) thirdOpenT13B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B4
theorem thirdOpenT13B5S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B5 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 1 4 (by decide +kernel) thirdOpenT13B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B5
theorem thirdOpenT13B6S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B6 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 1 2 1 (by decide +kernel) thirdOpenT13B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B6
theorem thirdOpenT13B7S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B7 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 0 4 (by decide +kernel) thirdOpenT13B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B7
theorem thirdOpenT13B8S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B8 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 2 1 1 (by decide +kernel) thirdOpenT13B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B8
theorem thirdOpenT13B9S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT13B9 : blockCheck thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 2, 1⟩ 3 0 1 (by decide +kernel) thirdOpenT13B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT13B9

end Conjectures.Erdos.P931.JetThirdCore
