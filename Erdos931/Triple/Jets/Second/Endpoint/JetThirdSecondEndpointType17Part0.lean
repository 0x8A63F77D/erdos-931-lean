module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT17B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B0S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B0S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B0S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B0S48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 48 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B0J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 12 secondEndpointT17B0S0 secondEndpointT17B0S12
theorem secondEndpointT17B0J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 12 secondEndpointT17B0J24 secondEndpointT17B0S24
theorem secondEndpointT17B0J48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 12 secondEndpointT17B0J36 secondEndpointT17B0S36
theorem secondEndpointT17B0J53 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 53 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 5 secondEndpointT17B0J48 secondEndpointT17B0S48
theorem secondEndpointT17B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 53 (by decide +kernel) secondEndpointT17B0J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B0

end Conjectures.Erdos.P931.JetThirdCore
