module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT9B0S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT9B0 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 4 (by decide +kernel) secondEndpointT9B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT9B0
theorem secondEndpointT9B1S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT9B1 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 1 (by decide +kernel) secondEndpointT9B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT9B1

end Conjectures.Erdos.P931.JetThirdCore
