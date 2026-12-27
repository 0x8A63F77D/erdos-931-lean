module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT17B15S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B15 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 1 11 (by decide +kernel) secondOpenT17B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B15
theorem secondOpenT17B16S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B16 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 2 4 (by decide +kernel) secondOpenT17B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B16
theorem secondOpenT17B17S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B17 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 3 3 1 (by decide +kernel) secondOpenT17B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B17
theorem secondOpenT17B18S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B18S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B18J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 4 secondOpenT17B18S0 secondOpenT17B18S12
theorem secondOpenT17B18 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 0 16 (by decide +kernel) secondOpenT17B18J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B18
theorem secondOpenT17B19S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B19 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 1 7 (by decide +kernel) secondOpenT17B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B19
theorem secondOpenT17B20S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B20 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 4 2 2 (by decide +kernel) secondOpenT17B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B20
theorem secondOpenT17B21S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B21 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 0 11 (by decide +kernel) secondOpenT17B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B21
theorem secondOpenT17B22S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B22 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 1 4 (by decide +kernel) secondOpenT17B22S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B22
theorem secondOpenT17B23S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B23 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 5 2 1 (by decide +kernel) secondOpenT17B23S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B23
theorem secondOpenT17B24S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B24 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 0 7 (by decide +kernel) secondOpenT17B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B24
theorem secondOpenT17B25S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B25 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 6 1 2 (by decide +kernel) secondOpenT17B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B25
theorem secondOpenT17B26S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B26 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 0 4 (by decide +kernel) secondOpenT17B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B26
theorem secondOpenT17B27S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B27 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 7 1 1 (by decide +kernel) secondOpenT17B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B27
theorem secondOpenT17B28S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B28 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 8 0 2 (by decide +kernel) secondOpenT17B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B28
theorem secondOpenT17B29S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT17B29 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 2⟩ 9 0 1 (by decide +kernel) secondOpenT17B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT17B29

end Conjectures.Erdos.P931.JetThirdCore
