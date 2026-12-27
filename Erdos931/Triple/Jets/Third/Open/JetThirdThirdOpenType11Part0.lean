module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT11B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B0S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B0S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B0J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 12 thirdOpenT11B0S0 thirdOpenT11B0S12
theorem thirdOpenT11B0J31 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 7 thirdOpenT11B0J24 thirdOpenT11B0S24
theorem thirdOpenT11B0 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 0 31 (by decide +kernel) thirdOpenT11B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B0
theorem thirdOpenT11B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B1 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 0 1 7 (by decide +kernel) thirdOpenT11B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B1
theorem thirdOpenT11B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B2S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B2J23 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 11 thirdOpenT11B2S0 thirdOpenT11B2S12
theorem thirdOpenT11B2 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 0 23 (by decide +kernel) thirdOpenT11B2J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B2
theorem thirdOpenT11B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B3 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 1 1 4 (by decide +kernel) thirdOpenT11B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B3
theorem thirdOpenT11B4S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B4S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B4J16 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 4 thirdOpenT11B4S0 thirdOpenT11B4S12
theorem thirdOpenT11B4 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 0 16 (by decide +kernel) thirdOpenT11B4J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B4
theorem thirdOpenT11B5S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT11B5 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 2⟩ 2 1 2 (by decide +kernel) thirdOpenT11B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT11B5

end Conjectures.Erdos.P931.JetThirdCore
