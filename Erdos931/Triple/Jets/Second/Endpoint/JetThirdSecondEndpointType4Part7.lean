module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B15S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B15S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B15J23 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 11 secondEndpointT4B15S0 secondEndpointT4B15S12
theorem secondEndpointT4B15 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 23 (by decide +kernel) secondEndpointT4B15J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B15
theorem secondEndpointT4B16S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B16S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B16J16 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 4 secondEndpointT4B16S0 secondEndpointT4B16S12
theorem secondEndpointT4B16 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 16 (by decide +kernel) secondEndpointT4B16J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B16
theorem secondEndpointT4B17S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B17 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 5 11 (by decide +kernel) secondEndpointT4B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B17
theorem secondEndpointT4B18S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B18 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 6 7 (by decide +kernel) secondEndpointT4B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B18
theorem secondEndpointT4B19S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B19 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 7 4 (by decide +kernel) secondEndpointT4B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B19
theorem secondEndpointT4B20S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B20 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 8 2 (by decide +kernel) secondEndpointT4B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B20
theorem secondEndpointT4B21S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B21 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 9 1 (by decide +kernel) secondEndpointT4B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B21

end Conjectures.Erdos.P931.JetThirdCore
