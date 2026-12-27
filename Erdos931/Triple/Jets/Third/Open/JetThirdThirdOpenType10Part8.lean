module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B22S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B22S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B22S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B22J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 12 thirdOpenT10B22S0 thirdOpenT10B22S12
theorem thirdOpenT10B22J31 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 7 thirdOpenT10B22J24 thirdOpenT10B22S24
theorem thirdOpenT10B22 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 0 31 (by decide +kernel) thirdOpenT10B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B22
theorem thirdOpenT10B23S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B23S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B23J16 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 4 thirdOpenT10B23S0 thirdOpenT10B23S12
theorem thirdOpenT10B23 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 1 16 (by decide +kernel) thirdOpenT10B23J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B23
theorem thirdOpenT10B24S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B24 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 2 7 (by decide +kernel) thirdOpenT10B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B24
theorem thirdOpenT10B25S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B25 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 4 3 2 (by decide +kernel) thirdOpenT10B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B25
theorem thirdOpenT10B26S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B26S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B26J23 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 11 thirdOpenT10B26S0 thirdOpenT10B26S12
theorem thirdOpenT10B26 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 0 23 (by decide +kernel) thirdOpenT10B26J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B26

end Conjectures.Erdos.P931.JetThirdCore
