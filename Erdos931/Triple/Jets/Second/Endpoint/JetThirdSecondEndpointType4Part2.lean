module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B2S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B2S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B2S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B2S36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B2S48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 48 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B2J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 12 secondEndpointT4B2S0 secondEndpointT4B2S12
theorem secondEndpointT4B2J36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 12 secondEndpointT4B2J24 secondEndpointT4B2S24
theorem secondEndpointT4B2J48 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 12 secondEndpointT4B2J36 secondEndpointT4B2S36
theorem secondEndpointT4B2J53 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 53 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 5 secondEndpointT4B2J48 secondEndpointT4B2S48
theorem secondEndpointT4B2 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 53 (by decide +kernel) secondEndpointT4B2J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B2

end Conjectures.Erdos.P931.JetThirdCore
