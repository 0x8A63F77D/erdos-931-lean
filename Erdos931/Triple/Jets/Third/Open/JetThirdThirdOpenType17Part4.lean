module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT17B15S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B15 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 11 (by decide +kernel) thirdOpenT17B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B15
theorem thirdOpenT17B16S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B16 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 4 (by decide +kernel) thirdOpenT17B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B16
theorem thirdOpenT17B17S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B17 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 1 (by decide +kernel) thirdOpenT17B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B17
theorem thirdOpenT17B18S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B18S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B18J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 4 thirdOpenT17B18S0 thirdOpenT17B18S12
theorem thirdOpenT17B18 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 16 (by decide +kernel) thirdOpenT17B18J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B18
theorem thirdOpenT17B19S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B19 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 7 (by decide +kernel) thirdOpenT17B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B19
theorem thirdOpenT17B20S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B20 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 2 (by decide +kernel) thirdOpenT17B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B20
theorem thirdOpenT17B21S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B21 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 11 (by decide +kernel) thirdOpenT17B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B21
theorem thirdOpenT17B22S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B22 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 4 (by decide +kernel) thirdOpenT17B22S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B22
theorem thirdOpenT17B23S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B23 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 1 (by decide +kernel) thirdOpenT17B23S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B23
theorem thirdOpenT17B24S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B24 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 7 (by decide +kernel) thirdOpenT17B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B24
theorem thirdOpenT17B25S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B25 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 2 (by decide +kernel) thirdOpenT17B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B25
theorem thirdOpenT17B26S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B26 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 4 (by decide +kernel) thirdOpenT17B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B26
theorem thirdOpenT17B27S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B27 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 1 (by decide +kernel) thirdOpenT17B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B27
theorem thirdOpenT17B28S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B28 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 2 (by decide +kernel) thirdOpenT17B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B28
theorem thirdOpenT17B29S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B29 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 1 (by decide +kernel) thirdOpenT17B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B29

end Conjectures.Erdos.P931.JetThirdCore
