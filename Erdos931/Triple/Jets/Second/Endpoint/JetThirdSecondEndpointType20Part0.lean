module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT20B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 5⟩ 0 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT20B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 5⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 5⟩ 0 0 1 (by decide +kernel) secondEndpointT20B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT20B0

end Conjectures.Erdos.P931.JetThirdCore
