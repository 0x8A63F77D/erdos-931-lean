module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B12S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B12S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B12S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B12S36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B12S48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B12J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 12 secondEndpointT4B12S0 secondEndpointT4B12S12
theorem secondEndpointT4B12J36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 12 secondEndpointT4B12J24 secondEndpointT4B12S24
theorem secondEndpointT4B12J48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 12 secondEndpointT4B12J36 secondEndpointT4B12S36
theorem secondEndpointT4B12J53 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 5 secondEndpointT4B12J48 secondEndpointT4B12S48
theorem secondEndpointT4B12 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 53 (by decide +kernel) secondEndpointT4B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B12

end Conjectures.Erdos.P931.JetThirdCore
