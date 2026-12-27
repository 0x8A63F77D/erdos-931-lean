module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT9B0S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT9B0 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 4 (by decide +kernel) firstEndpointT9B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT9B0
theorem firstEndpointT9B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT9B1 : blockCheck firstEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 1 (by decide +kernel) firstEndpointT9B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT9B1

end Conjectures.Erdos.P931.JetThirdCore
