module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT18B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B0S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B0J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 11 thirdOpenT18B0S0 thirdOpenT18B0S12
theorem thirdOpenT18B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 23 (by decide +kernel) thirdOpenT18B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B0
theorem thirdOpenT18B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B1 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 7 (by decide +kernel) thirdOpenT18B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B1
theorem thirdOpenT18B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B2 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 1 (by decide +kernel) thirdOpenT18B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B2
theorem thirdOpenT18B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B3S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B3J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 4 thirdOpenT18B3S0 thirdOpenT18B3S12
theorem thirdOpenT18B3 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 16 (by decide +kernel) thirdOpenT18B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B3
theorem thirdOpenT18B4S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B4 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 4 (by decide +kernel) thirdOpenT18B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B4
theorem thirdOpenT18B5S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B5 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 11 (by decide +kernel) thirdOpenT18B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B5
theorem thirdOpenT18B6S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B6 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 2 (by decide +kernel) thirdOpenT18B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B6
theorem thirdOpenT18B7S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B7 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 7 (by decide +kernel) thirdOpenT18B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B7
theorem thirdOpenT18B8S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B8 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 1 (by decide +kernel) thirdOpenT18B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B8
theorem thirdOpenT18B9S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B9 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 4 (by decide +kernel) thirdOpenT18B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B9
theorem thirdOpenT18B10S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B10 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 2 (by decide +kernel) thirdOpenT18B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B10
theorem thirdOpenT18B11S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT18B11 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 1 (by decide +kernel) thirdOpenT18B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT18B11

end Conjectures.Erdos.P931.JetThirdCore
