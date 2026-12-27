module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B0S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B0S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B0S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B0S36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B0S48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B0S60 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 60 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B0S72 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 72 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B0J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 12 secondEndpointT4B0S0 secondEndpointT4B0S12
theorem secondEndpointT4B0J36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 12 secondEndpointT4B0J24 secondEndpointT4B0S24
theorem secondEndpointT4B0J48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 12 secondEndpointT4B0J36 secondEndpointT4B0S36
theorem secondEndpointT4B0J60 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 12 secondEndpointT4B0J48 secondEndpointT4B0S48
theorem secondEndpointT4B0J72 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 12 secondEndpointT4B0J60 secondEndpointT4B0S60
theorem secondEndpointT4B0J83 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 11 secondEndpointT4B0J72 secondEndpointT4B0S72
theorem secondEndpointT4B0 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 83 (by decide +kernel) secondEndpointT4B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B0

end Conjectures.Erdos.P931.JetThirdCore
