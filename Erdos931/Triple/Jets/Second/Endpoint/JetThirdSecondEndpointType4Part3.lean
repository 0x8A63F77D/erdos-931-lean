module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B3S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B3S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B3S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B3S36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B3J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 12 12 secondEndpointT4B3S0 secondEndpointT4B3S12
theorem secondEndpointT4B3J36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 24 12 secondEndpointT4B3J24 secondEndpointT4B3S24
theorem secondEndpointT4B3J41 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 0 36 5 secondEndpointT4B3J36 secondEndpointT4B3S36
theorem secondEndpointT4B3 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 3 41 (by decide +kernel) secondEndpointT4B3J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B3
theorem secondEndpointT4B4S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B4S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B4S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B4J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 12 12 secondEndpointT4B4S0 secondEndpointT4B4S12
theorem secondEndpointT4B4J31 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 0 24 7 secondEndpointT4B4J24 secondEndpointT4B4S24
theorem secondEndpointT4B4 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 4 31 (by decide +kernel) secondEndpointT4B4J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B4

end Conjectures.Erdos.P931.JetThirdCore
