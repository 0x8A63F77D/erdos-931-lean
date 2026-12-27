module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT21B4S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B4 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 7 (by decide +kernel) thirdOpenT21B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B4
theorem thirdOpenT21B5S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B5 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 4 (by decide +kernel) thirdOpenT21B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B5
theorem thirdOpenT21B6S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B6 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 2 (by decide +kernel) thirdOpenT21B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B6
theorem thirdOpenT21B7S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B7 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 1 (by decide +kernel) thirdOpenT21B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B7
theorem thirdOpenT21B8S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B8S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B8J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 4 thirdOpenT21B8S0 thirdOpenT21B8S12
theorem thirdOpenT21B8 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 16 (by decide +kernel) thirdOpenT21B8J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B8
theorem thirdOpenT21B9S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B9 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 11 (by decide +kernel) thirdOpenT21B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B9
theorem thirdOpenT21B10S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B10 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 7 (by decide +kernel) thirdOpenT21B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B10
theorem thirdOpenT21B11S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B11 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 4 (by decide +kernel) thirdOpenT21B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B11
theorem thirdOpenT21B12S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B12 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 2 (by decide +kernel) thirdOpenT21B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B12
theorem thirdOpenT21B13S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B13 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 1 (by decide +kernel) thirdOpenT21B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B13
theorem thirdOpenT21B14S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B14 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 7 (by decide +kernel) thirdOpenT21B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B14
theorem thirdOpenT21B15S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B15 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 4 (by decide +kernel) thirdOpenT21B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B15
theorem thirdOpenT21B16S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B16 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 2 (by decide +kernel) thirdOpenT21B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B16
theorem thirdOpenT21B17S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B17 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 1 (by decide +kernel) thirdOpenT21B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B17
theorem thirdOpenT21B18S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B18 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 2 (by decide +kernel) thirdOpenT21B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B18
theorem thirdOpenT21B19S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B19 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 1 (by decide +kernel) thirdOpenT21B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B19

end Conjectures.Erdos.P931.JetThirdCore
