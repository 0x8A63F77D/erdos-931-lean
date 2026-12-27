module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B1S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B1S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B1S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B1S48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 48 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B1J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 12 12 secondEndpointT16B1S0 secondEndpointT16B1S12
theorem secondEndpointT16B1J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 24 12 secondEndpointT16B1J24 secondEndpointT16B1S24
theorem secondEndpointT16B1J48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 36 12 secondEndpointT16B1J36 secondEndpointT16B1S36
theorem secondEndpointT16B1J53 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 53 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 0 48 5 secondEndpointT16B1J48 secondEndpointT16B1S48
theorem secondEndpointT16B1 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 1 53 (by decide +kernel) secondEndpointT16B1J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B1

end Conjectures.Erdos.P931.JetThirdCore
