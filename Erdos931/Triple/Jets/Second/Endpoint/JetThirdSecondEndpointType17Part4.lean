module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT17B15S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B15 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 11 (by decide +kernel) secondEndpointT17B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B15
theorem secondEndpointT17B16S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B16 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 4 (by decide +kernel) secondEndpointT17B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B16
theorem secondEndpointT17B17S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B17 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 1 (by decide +kernel) secondEndpointT17B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B17
theorem secondEndpointT17B18S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B18S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B18J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 4 secondEndpointT17B18S0 secondEndpointT17B18S12
theorem secondEndpointT17B18 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 16 (by decide +kernel) secondEndpointT17B18J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B18
theorem secondEndpointT17B19S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B19 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 7 (by decide +kernel) secondEndpointT17B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B19
theorem secondEndpointT17B20S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B20 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 2 (by decide +kernel) secondEndpointT17B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B20
theorem secondEndpointT17B21S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B21 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 11 (by decide +kernel) secondEndpointT17B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B21
theorem secondEndpointT17B22S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B22 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 4 (by decide +kernel) secondEndpointT17B22S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B22
theorem secondEndpointT17B23S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B23 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 1 (by decide +kernel) secondEndpointT17B23S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B23
theorem secondEndpointT17B24S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B24 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 7 (by decide +kernel) secondEndpointT17B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B24
theorem secondEndpointT17B25S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B25 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 2 (by decide +kernel) secondEndpointT17B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B25
theorem secondEndpointT17B26S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B26 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 4 (by decide +kernel) secondEndpointT17B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B26
theorem secondEndpointT17B27S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B27 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 1 (by decide +kernel) secondEndpointT17B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B27
theorem secondEndpointT17B28S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B28 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 2 (by decide +kernel) secondEndpointT17B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B28
theorem secondEndpointT17B29S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B29 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 1 (by decide +kernel) secondEndpointT17B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B29

end Conjectures.Erdos.P931.JetThirdCore
