module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B2S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B2S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B2J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 12 thirdOpenT10B2S0 thirdOpenT10B2S12
theorem thirdOpenT10B2J31 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 7 thirdOpenT10B2J24 thirdOpenT10B2S24
theorem thirdOpenT10B2 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 2 31 (by decide +kernel) thirdOpenT10B2J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B2
theorem thirdOpenT10B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B3S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B3J16 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 4 thirdOpenT10B3S0 thirdOpenT10B3S12
theorem thirdOpenT10B3 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 3 16 (by decide +kernel) thirdOpenT10B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B3
theorem thirdOpenT10B4S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B4 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 4 7 (by decide +kernel) thirdOpenT10B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B4
theorem thirdOpenT10B5S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B5 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 0 5 2 (by decide +kernel) thirdOpenT10B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B5

end Conjectures.Erdos.P931.JetThirdCore
