module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B1S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B1S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B1S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B1S36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B1S48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 48 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B1S60 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 60 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B1J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 12 secondEndpointT4B1S0 secondEndpointT4B1S12
theorem secondEndpointT4B1J36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 12 secondEndpointT4B1J24 secondEndpointT4B1S24
theorem secondEndpointT4B1J48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 12 secondEndpointT4B1J36 secondEndpointT4B1S36
theorem secondEndpointT4B1J60 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 12 secondEndpointT4B1J48 secondEndpointT4B1S48
theorem secondEndpointT4B1J67 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 67 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 7 secondEndpointT4B1J60 secondEndpointT4B1S60
theorem secondEndpointT4B1 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 67 (by decide +kernel) secondEndpointT4B1J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B1

end Conjectures.Erdos.P931.JetThirdCore
