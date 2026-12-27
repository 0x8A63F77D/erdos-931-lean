module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B23S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B23S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B23J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 11 thirdOpenT16B23S0 thirdOpenT16B23S12
theorem thirdOpenT16B23 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 2 23 (by decide +kernel) thirdOpenT16B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B23
theorem thirdOpenT16B24S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B24S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B24J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 4 thirdOpenT16B24S0 thirdOpenT16B24S12
theorem thirdOpenT16B24 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 3 16 (by decide +kernel) thirdOpenT16B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B24
theorem thirdOpenT16B25S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 4 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B25 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 4 11 (by decide +kernel) thirdOpenT16B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B25
theorem thirdOpenT16B26S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 5 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B26 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 5 7 (by decide +kernel) thirdOpenT16B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B26
theorem thirdOpenT16B27S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 6 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B27 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 6 4 (by decide +kernel) thirdOpenT16B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B27
theorem thirdOpenT16B28S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 7 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B28 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 7 2 (by decide +kernel) thirdOpenT16B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B28
theorem thirdOpenT16B29S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 8 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B29 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 8 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 2 8 1 (by decide +kernel) thirdOpenT16B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B29

end Conjectures.Erdos.P931.JetThirdCore
