module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B0S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B0S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B0S36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 36 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B0S48 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 48 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B0S60 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 60 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B0S72 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 72 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B0J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 12 thirdOpenT10B0S0 thirdOpenT10B0S12
theorem thirdOpenT10B0J36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 12 thirdOpenT10B0J24 thirdOpenT10B0S24
theorem thirdOpenT10B0J48 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 12 thirdOpenT10B0J36 thirdOpenT10B0S36
theorem thirdOpenT10B0J60 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 12 thirdOpenT10B0J48 thirdOpenT10B0S48
theorem thirdOpenT10B0J72 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 12 thirdOpenT10B0J60 thirdOpenT10B0S60
theorem thirdOpenT10B0J83 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 11 thirdOpenT10B0J72 thirdOpenT10B0S72
theorem thirdOpenT10B0 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 0 83 (by decide +kernel) thirdOpenT10B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B0

end Conjectures.Erdos.P931.JetThirdCore
