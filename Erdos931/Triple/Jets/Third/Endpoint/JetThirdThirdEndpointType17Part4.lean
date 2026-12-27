module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT17B15S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B15 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 11 (by decide +kernel) thirdEndpointT17B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B15
theorem thirdEndpointT17B16S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B16 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 4 (by decide +kernel) thirdEndpointT17B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B16
theorem thirdEndpointT17B17S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B17 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 1 (by decide +kernel) thirdEndpointT17B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B17
theorem thirdEndpointT17B18S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B18S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B18J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 4 thirdEndpointT17B18S0 thirdEndpointT17B18S12
theorem thirdEndpointT17B18 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 16 (by decide +kernel) thirdEndpointT17B18J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B18
theorem thirdEndpointT17B19S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B19 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 7 (by decide +kernel) thirdEndpointT17B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B19
theorem thirdEndpointT17B20S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B20 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 2 (by decide +kernel) thirdEndpointT17B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B20
theorem thirdEndpointT17B21S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B21 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 11 (by decide +kernel) thirdEndpointT17B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B21
theorem thirdEndpointT17B22S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B22 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 4 (by decide +kernel) thirdEndpointT17B22S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B22
theorem thirdEndpointT17B23S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B23 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 1 (by decide +kernel) thirdEndpointT17B23S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B23
theorem thirdEndpointT17B24S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B24 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 7 (by decide +kernel) thirdEndpointT17B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B24
theorem thirdEndpointT17B25S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B25 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 2 (by decide +kernel) thirdEndpointT17B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B25
theorem thirdEndpointT17B26S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B26 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 4 (by decide +kernel) thirdEndpointT17B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B26
theorem thirdEndpointT17B27S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B27 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 1 (by decide +kernel) thirdEndpointT17B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B27
theorem thirdEndpointT17B28S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B28 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 2 (by decide +kernel) thirdEndpointT17B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B28
theorem thirdEndpointT17B29S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B29 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 1 (by decide +kernel) thirdEndpointT17B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B29

end Conjectures.Erdos.P931.JetThirdCore
