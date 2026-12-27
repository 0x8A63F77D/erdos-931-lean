module
public import Erdos931.Triple.Jets.First.Open.JetThirdFirstOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck
@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstOpenT17B15S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B15 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 11 (by decide +kernel) firstOpenT17B15S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B15
theorem firstOpenT17B16S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B16 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 4 (by decide +kernel) firstOpenT17B16S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B16
theorem firstOpenT17B17S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B17 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 1 (by decide +kernel) firstOpenT17B17S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B17
theorem firstOpenT17B18S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B18S12 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 12 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B18J16 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 16 = true :=
  blockSlice_join firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 4 firstOpenT17B18S0 firstOpenT17B18S12
theorem firstOpenT17B18 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 16 (by decide +kernel) firstOpenT17B18J16

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B18
theorem firstOpenT17B19S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B19 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 7 (by decide +kernel) firstOpenT17B19S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B19
theorem firstOpenT17B20S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B20 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 2 (by decide +kernel) firstOpenT17B20S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B20
theorem firstOpenT17B21S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 0 11 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B21 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 11 (by decide +kernel) firstOpenT17B21S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B21
theorem firstOpenT17B22S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B22 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 4 (by decide +kernel) firstOpenT17B22S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B22
theorem firstOpenT17B23S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B23 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 1 (by decide +kernel) firstOpenT17B23S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B23
theorem firstOpenT17B24S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 0 7 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B24 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 7 (by decide +kernel) firstOpenT17B24S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B24
theorem firstOpenT17B25S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B25 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 2 (by decide +kernel) firstOpenT17B25S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B25
theorem firstOpenT17B26S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 0 4 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B26 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 4 (by decide +kernel) firstOpenT17B26S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B26
theorem firstOpenT17B27S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B27 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 1 (by decide +kernel) firstOpenT17B27S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B27
theorem firstOpenT17B28S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 0 2 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B28 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 2 (by decide +kernel) firstOpenT17B28S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B28
theorem firstOpenT17B29S0 : blockSlice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 0 1 = true := Specialized.firstOpen.fastProj (by decide) (by decide +kernel)
theorem firstOpenT17B29 : blockCheck firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 = true := by
  exact blockCheck_of_slice firstOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 1 (by decide +kernel) firstOpenT17B29S0

#print axioms Conjectures.Erdos.P931.JetThirdCore.firstOpenT17B29

end Conjectures.Erdos.P931.JetThirdCore
