module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT10B17S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B17S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 12 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B17J24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 12 firstOpenT10B17S0 firstOpenT10B17S12
theorem firstOpenT10B17S24 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 24 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B17J36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 12 firstOpenT10B17J24 firstOpenT10B17S24
theorem firstOpenT10B17S36 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 36 5 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B17J41 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 41 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 5 firstOpenT10B17J36 firstOpenT10B17S36
theorem firstOpenT10B17 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 0 41 (by decide +kernel) firstOpenT10B17J41

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B17
theorem firstOpenT10B18S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B18S12 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 12 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B18J23 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 11 firstOpenT10B18S0 firstOpenT10B18S12
theorem firstOpenT10B18 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 1 23 (by decide +kernel) firstOpenT10B18J23

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B18
theorem firstOpenT10B19S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B19 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 2 11 (by decide +kernel) firstOpenT10B19S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B19
theorem firstOpenT10B20S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B20 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 3 4 (by decide +kernel) firstOpenT10B20S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B20
theorem firstOpenT10B21S0 : blockSlice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT10B21 : blockCheck firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 0, 1, 1⟩ 3 4 1 (by decide +kernel) firstOpenT10B21S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT10B21

end Conjectures.Erdos.P931.JetThirdCore
