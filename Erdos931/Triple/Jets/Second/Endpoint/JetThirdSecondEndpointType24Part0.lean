module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT24B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT24B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 4 (by decide +kernel) secondEndpointT24B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT24B0
theorem secondEndpointT24B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT24B1 : blockCheck secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 2 (by decide +kernel) secondEndpointT24B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT24B1
theorem secondEndpointT24B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT24B2 : blockCheck secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 1 (by decide +kernel) secondEndpointT24B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT24B2

end Conjectures.Erdos.P931.JetThirdCore
