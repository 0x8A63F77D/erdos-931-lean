module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT20B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 5⟩ 0 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT20B0 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 5⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 5⟩ 0 0 1 (by decide +kernel) firstEndpointT20B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT20B0

end Conjectures.Erdos.P931.JetThirdCore
