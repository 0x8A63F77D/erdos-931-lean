module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B0S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B0S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B0S36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B0S48 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 48 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B0S60 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 60 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B0S72 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 72 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B0J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 12 secondEndpointT10B0S0 secondEndpointT10B0S12
theorem secondEndpointT10B0J36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 12 secondEndpointT10B0J24 secondEndpointT10B0S24
theorem secondEndpointT10B0J48 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 12 secondEndpointT10B0J36 secondEndpointT10B0S36
theorem secondEndpointT10B0J60 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 12 secondEndpointT10B0J48 secondEndpointT10B0S48
theorem secondEndpointT10B0J72 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 12 secondEndpointT10B0J60 secondEndpointT10B0S60
theorem secondEndpointT10B0J83 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 11 secondEndpointT10B0J72 secondEndpointT10B0S72
theorem secondEndpointT10B0 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 83 (by decide +kernel) secondEndpointT10B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B0

end Conjectures.Erdos.P931.JetThirdCore
