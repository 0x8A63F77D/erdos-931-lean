module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT3B0S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT3B0 : blockCheck secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 11 (by decide +kernel) secondEndpointT3B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT3B0
theorem secondEndpointT3B1S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT3B1 : blockCheck secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 4 (by decide +kernel) secondEndpointT3B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT3B1
theorem secondEndpointT3B2S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT3B2 : blockCheck secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 1 (by decide +kernel) secondEndpointT3B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT3B2
theorem secondEndpointT3B3S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT3B3 : blockCheck secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 1 (by decide +kernel) secondEndpointT3B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT3B3

end Conjectures.Erdos.P931.JetThirdCore
