module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT6B0S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT6B0S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT6B0J16 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 4 secondEndpointT6B0S0 secondEndpointT6B0S12
theorem secondEndpointT6B0 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 16 (by decide +kernel) secondEndpointT6B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT6B0
theorem secondEndpointT6B1S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT6B1 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 4 (by decide +kernel) secondEndpointT6B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT6B1
theorem secondEndpointT6B2S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT6B2 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 7 (by decide +kernel) secondEndpointT6B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT6B2
theorem secondEndpointT6B3S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT6B3 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 1 (by decide +kernel) secondEndpointT6B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT6B3
theorem secondEndpointT6B4S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT6B4 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 2 (by decide +kernel) secondEndpointT6B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT6B4

end Conjectures.Erdos.P931.JetThirdCore
