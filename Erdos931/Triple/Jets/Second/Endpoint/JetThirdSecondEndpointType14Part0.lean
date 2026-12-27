module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT14B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 2⟩ 0 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT14B0 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 2⟩ 0 0 4 (by decide +kernel) secondEndpointT14B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT14B0
theorem secondEndpointT14B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 2⟩ 1 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT14B1 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 2⟩ 1 0 1 (by decide +kernel) secondEndpointT14B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT14B1

end Conjectures.Erdos.P931.JetThirdCore
