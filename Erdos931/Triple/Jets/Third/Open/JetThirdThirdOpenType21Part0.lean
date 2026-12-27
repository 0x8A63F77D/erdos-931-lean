module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT21B0S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B0S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B0S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B0J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 12 thirdOpenT21B0S0 thirdOpenT21B0S12
theorem thirdOpenT21B0J31 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 7 thirdOpenT21B0J24 thirdOpenT21B0S24
theorem thirdOpenT21B0 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 0 31 (by decide +kernel) thirdOpenT21B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B0
theorem thirdOpenT21B1S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B1S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B1J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 11 thirdOpenT21B1S0 thirdOpenT21B1S12
theorem thirdOpenT21B1 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 1 23 (by decide +kernel) thirdOpenT21B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B1
theorem thirdOpenT21B2S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B2S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B2J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 4 thirdOpenT21B2S0 thirdOpenT21B2S12
theorem thirdOpenT21B2 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 2 16 (by decide +kernel) thirdOpenT21B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B2
theorem thirdOpenT21B3S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT21B3 : blockCheck thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 3 11 (by decide +kernel) thirdOpenT21B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT21B3

end Conjectures.Erdos.P931.JetThirdCore
