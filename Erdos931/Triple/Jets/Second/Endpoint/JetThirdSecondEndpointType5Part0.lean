module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT5B0S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B0S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B0S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B0S36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B0J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 12 secondEndpointT5B0S0 secondEndpointT5B0S12
theorem secondEndpointT5B0J36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 12 secondEndpointT5B0J24 secondEndpointT5B0S24
theorem secondEndpointT5B0J41 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 5 secondEndpointT5B0J36 secondEndpointT5B0S36
theorem secondEndpointT5B0 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 41 (by decide +kernel) secondEndpointT5B0J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B0
theorem secondEndpointT5B1S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B1S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B1J23 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 11 secondEndpointT5B1S0 secondEndpointT5B1S12
theorem secondEndpointT5B1 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 23 (by decide +kernel) secondEndpointT5B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B1
theorem secondEndpointT5B2S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 2 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B2 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 2 11 (by decide +kernel) secondEndpointT5B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B2
theorem secondEndpointT5B3S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 3 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B3 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 3 4 (by decide +kernel) secondEndpointT5B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B3
theorem secondEndpointT5B4S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 4 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B4 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 4 1 (by decide +kernel) secondEndpointT5B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B4

end Conjectures.Erdos.P931.JetThirdCore
