module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B17S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B17S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 12 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B17S24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 24 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B17S36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 36 5 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B17J24 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 12 thirdOpenT10B17S0 thirdOpenT10B17S12
theorem thirdOpenT10B17J36 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 12 thirdOpenT10B17J24 thirdOpenT10B17S24
theorem thirdOpenT10B17J41 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 41 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 5 thirdOpenT10B17J36 thirdOpenT10B17S36
theorem thirdOpenT10B17 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 41 (by decide +kernel) thirdOpenT10B17J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B17
theorem thirdOpenT10B18S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B18S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B18J23 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 11 thirdOpenT10B18S0 thirdOpenT10B18S12
theorem thirdOpenT10B18 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 23 (by decide +kernel) thirdOpenT10B18J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B18
theorem thirdOpenT10B19S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B19 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 11 (by decide +kernel) thirdOpenT10B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B19
theorem thirdOpenT10B20S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B20 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 4 (by decide +kernel) thirdOpenT10B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B20
theorem thirdOpenT10B21S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B21 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 1 (by decide +kernel) thirdOpenT10B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B21

end Conjectures.Erdos.P931.JetThirdCore
