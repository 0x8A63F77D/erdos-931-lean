module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT17B10S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B10S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B10S24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 24 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B10J24 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 12 thirdOpenT17B10S0 thirdOpenT17B10S12
theorem thirdOpenT17B10J31 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 31 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 7 thirdOpenT17B10J24 thirdOpenT17B10S24
theorem thirdOpenT17B10 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 0 31 (by decide +kernel) thirdOpenT17B10J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B10
theorem thirdOpenT17B11S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B11S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B11J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 4 thirdOpenT17B11S0 thirdOpenT17B11S12
theorem thirdOpenT17B11 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 1 16 (by decide +kernel) thirdOpenT17B11J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B11
theorem thirdOpenT17B12S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B12 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 2 7 (by decide +kernel) thirdOpenT17B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B12
theorem thirdOpenT17B13S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B13 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 2 3 2 (by decide +kernel) thirdOpenT17B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B13
theorem thirdOpenT17B14S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B14S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT17B14J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 11 thirdOpenT17B14S0 thirdOpenT17B14S12
theorem thirdOpenT17B14 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 0 23 (by decide +kernel) thirdOpenT17B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT17B14

end Conjectures.Erdos.P931.JetThirdCore
