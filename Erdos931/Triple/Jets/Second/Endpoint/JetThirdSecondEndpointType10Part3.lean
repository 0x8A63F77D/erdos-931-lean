module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B6S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B6S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B6S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B6S36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B6S48 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 48 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B6S60 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 60 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B6J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 12 secondEndpointT10B6S0 secondEndpointT10B6S12
theorem secondEndpointT10B6J36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 12 secondEndpointT10B6J24 secondEndpointT10B6S24
theorem secondEndpointT10B6J48 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 12 secondEndpointT10B6J36 secondEndpointT10B6S36
theorem secondEndpointT10B6J60 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 12 secondEndpointT10B6J48 secondEndpointT10B6S48
theorem secondEndpointT10B6J67 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 67 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 7 secondEndpointT10B6J60 secondEndpointT10B6S60
theorem secondEndpointT10B6 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 67 (by decide +kernel) secondEndpointT10B6J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B6

end Conjectures.Erdos.P931.JetThirdCore
