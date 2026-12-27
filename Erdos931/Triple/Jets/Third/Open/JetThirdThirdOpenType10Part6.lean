module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B13S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B13S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B13S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B13J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 12 thirdOpenT10B13S0 thirdOpenT10B13S12
theorem thirdOpenT10B13J31 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 7 thirdOpenT10B13J24 thirdOpenT10B13S24
theorem thirdOpenT10B13 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 1 31 (by decide +kernel) thirdOpenT10B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B13
theorem thirdOpenT10B14S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B14S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B14J16 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 4 thirdOpenT10B14S0 thirdOpenT10B14S12
theorem thirdOpenT10B14 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 2 16 (by decide +kernel) thirdOpenT10B14J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B14
theorem thirdOpenT10B15S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B15 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 3 7 (by decide +kernel) thirdOpenT10B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B15
theorem thirdOpenT10B16S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B16 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 4 2 (by decide +kernel) thirdOpenT10B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B16

end Conjectures.Erdos.P931.JetThirdCore
