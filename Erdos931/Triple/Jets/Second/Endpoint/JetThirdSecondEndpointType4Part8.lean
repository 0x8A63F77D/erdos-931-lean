module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B22S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B22S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B22S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B22J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 12 12 secondEndpointT4B22S0 secondEndpointT4B22S12
theorem secondEndpointT4B22J31 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 0 24 7 secondEndpointT4B22J24 secondEndpointT4B22S24
theorem secondEndpointT4B22 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 0 31 (by decide +kernel) secondEndpointT4B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B22
theorem secondEndpointT4B23S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B23S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B23J23 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 0 12 11 secondEndpointT4B23S0 secondEndpointT4B23S12
theorem secondEndpointT4B23 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 1 23 (by decide +kernel) secondEndpointT4B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B23
theorem secondEndpointT4B24S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B24S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B24J16 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 0 12 4 secondEndpointT4B24S0 secondEndpointT4B24S12
theorem secondEndpointT4B24 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 2 16 (by decide +kernel) secondEndpointT4B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B24
theorem secondEndpointT4B25S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B25 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 2 3 11 (by decide +kernel) secondEndpointT4B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B25

end Conjectures.Erdos.P931.JetThirdCore
