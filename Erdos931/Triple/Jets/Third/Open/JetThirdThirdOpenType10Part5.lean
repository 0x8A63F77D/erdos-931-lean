module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B12S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B12S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B12S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B12S36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B12S48 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 48 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B12J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 12 12 thirdOpenT10B12S0 thirdOpenT10B12S12
theorem thirdOpenT10B12J36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 24 12 thirdOpenT10B12J24 thirdOpenT10B12S24
theorem thirdOpenT10B12J48 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 36 12 thirdOpenT10B12J36 thirdOpenT10B12S36
theorem thirdOpenT10B12J53 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 53 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 0 48 5 thirdOpenT10B12J48 thirdOpenT10B12S48
theorem thirdOpenT10B12 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 2 0 53 (by decide +kernel) thirdOpenT10B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B12

end Conjectures.Erdos.P931.JetThirdCore
