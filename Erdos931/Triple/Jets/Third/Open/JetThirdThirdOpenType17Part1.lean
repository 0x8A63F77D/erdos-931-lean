module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT17B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B1S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B1S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B1J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 12 thirdOpenT17B1S0 thirdOpenT17B1S12
theorem thirdOpenT17B1J31 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 7 thirdOpenT17B1J24 thirdOpenT17B1S24
theorem thirdOpenT17B1 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 1 31 (by decide +kernel) thirdOpenT17B1J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B1
theorem thirdOpenT17B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B2S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B2J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 4 thirdOpenT17B2S0 thirdOpenT17B2S12
theorem thirdOpenT17B2 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 2 16 (by decide +kernel) thirdOpenT17B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B2
theorem thirdOpenT17B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B3 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 3 7 (by decide +kernel) thirdOpenT17B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B3
theorem thirdOpenT17B4S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B4 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 0 4 2 (by decide +kernel) thirdOpenT17B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B4

end Conjectures.Erdos.P931.JetThirdCore
